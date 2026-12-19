import Target
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

open PowerSeries
namespace HannaPowers
noncomputable section

def ec (n : ℕ) (A : PowerSeries ℚ) : ℚ := (n.factorial : ℚ)*coeff n A

lemma ec_add (n : ℕ) (A B : PowerSeries ℚ) : ec n (A+B)=ec n A+ec n B := by
  simp [ec,mul_add]

lemma ec_neg (n : ℕ) (A : PowerSeries ℚ) : ec n (-A)= -ec n A := by
  simp [ec]

lemma ec_one (n : ℕ) : ec n 1=if n=0 then 1 else 0 := by
  unfold ec
  rw [coeff_one]
  split <;> rename_i h
  · subst n; norm_num
  · simp

lemma ec_mul (n : ℕ) (A B : PowerSeries ℚ) :
    ec n (A*B)=∑ i ∈ Finset.range (n+1), (n.choose i:ℚ)*ec i A*ec (n-i) B := by
  rw [ec,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h : (n.choose i:ℚ)*(i.factorial:ℚ)*((n-i).factorial:ℚ)=(n.factorial:ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  simp only [ec]
  linear_combination -h*coeff i A*coeff (n-i) B

def integral (A : PowerSeries ℚ) := ∀ n, ∃ a : ℤ, ec n A = (a:ℚ)

def ESeries : Subring (PowerSeries ℚ) where
  carrier := { A | integral A }
  zero_mem' := fun n => ⟨0,by simp [ec]⟩
  one_mem' := fun n => ⟨if n=0 then 1 else 0,by simp [ec_one]⟩
  add_mem' := by
    intro A B hA hB n
    obtain ⟨a,ha⟩ := hA n
    obtain ⟨b,hb⟩ := hB n
    exact ⟨a+b,by rw [ec_add,ha,hb,Int.cast_add]⟩
  neg_mem' := by
    intro A hA n
    obtain ⟨a,ha⟩ := hA n
    exact ⟨-a,by rw [ec_neg,ha,Int.cast_neg]⟩
  mul_mem' := by
    intro A B hA hB n
    choose a ha using hA
    choose b hb using hB
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i:ℤ)*a i*b (n-i),?_⟩
    rw [ec_mul,Int.cast_sum]
    simp only [ha,hb,Int.cast_mul,Int.cast_natCast]

def eCoeff (n : ℕ) : ESeries →+ ℤ where
  toFun A := Classical.choose (A.property n)
  map_zero' := by
    have h := Classical.choose_spec ((0:ESeries).property n)
    apply Int.cast_injective (α := ℚ)
    change ((Classical.choose ((0:ESeries).property n):ℤ):ℚ)=0
    rw [← h]
    simp [ec]
  map_add' := by
    intro A B
    have h := Classical.choose_spec ((A+B).property n)
    have ha := Classical.choose_spec (A.property n)
    have hb := Classical.choose_spec (B.property n)
    apply Int.cast_injective (α := ℚ)
    push_cast
    change ((Classical.choose ((A+B).property n):ℤ):ℚ)=
      ((Classical.choose (A.property n):ℤ):ℚ)+((Classical.choose (B.property n):ℤ):ℚ)
    rw [← h,← ha,← hb]
    exact ec_add _ _ _

lemma eCoeff_spec (n : ℕ) (A : ESeries) :
    ((eCoeff n A:ℤ):ℚ)=ec n A.val := (Classical.choose_spec (A.property n)).symm

lemma eCoeff_mul (n : ℕ) (A B : ESeries) :
    eCoeff n (A*B)=∑ i ∈ Finset.range (n+1), (n.choose i:ℤ)*eCoeff i A*eCoeff (n-i) B := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [eCoeff_spec]
  exact ec_mul _ _ _

lemma eCoeff_ext (A B : ESeries) (h : ∀ n, eCoeff n A = eCoeff n B) : A=B := by
  apply Subtype.ext
  ext n
  have hq := congrArg (fun x : ℤ => (x:ℚ)) (h n)
  rw [eCoeff_spec,eCoeff_spec,ec,ec] at hq
  exact mul_left_cancel₀ (by positivity : (n.factorial:ℚ)≠0) hq

def eMk (a : ℕ → ℤ) : ESeries := ⟨mk fun n => (a n:ℚ)/(n.factorial:ℚ),by
  intro n
  refine ⟨a n,?_⟩
  rw [ec,coeff_mk]
  field_simp⟩

lemma eCoeff_eMk (n : ℕ) (a : ℕ → ℤ) : eCoeff n (eMk a)=a n := by
  apply Int.cast_injective (α := ℚ)
  rw [eCoeff_spec]
  change ec n (mk fun n => (a n:ℚ)/(n.factorial:ℚ)) = _
  rw [ec,coeff_mk]
  field_simp

def eDeriv (A : ESeries) : ESeries := eMk fun n => eCoeff (n+1) A

lemma eDeriv_spec (A : ESeries) : (eDeriv A).val = derivative A.val := by
  ext n
  have h := eCoeff_spec (n+1) A
  rw [ec,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
  change coeff n (mk (fun n => (eCoeff (n+1) A:ℚ)/(n.factorial:ℚ))) = _
  rw [coeff_mk,coeff_derivative,h]
  field_simp

end
end HannaPowers
