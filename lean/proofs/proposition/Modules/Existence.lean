import Substitution

open PowerSeries
namespace HannaPowers
noncomputable section

lemma eCoeff_congr_mul (A B C D : ESeries) (n : ℕ)
    (hA : ∀ j ≤ n, eCoeff j A=eCoeff j C)
    (hB : ∀ j ≤ n, eCoeff j B=eCoeff j D) :
    eCoeff n (A*B)=eCoeff n (C*D) := by
  rw [eCoeff_mul,eCoeff_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [hA j (by omega),hB (n-j) (by omega)]

lemma eCoeff_congr_pow (A B : ESeries) (n k : ℕ)
    (h : ∀ j ≤ n, eCoeff j A=eCoeff j B) :
    eCoeff n (A^k)=eCoeff n (B^k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    apply eCoeff_congr_mul
    · intro j hj
      apply ih
      intro l hl
      exact h l (by omega)
    · exact h

lemma eCoeff_one (n : ℕ) : eCoeff n (1:ESeries)=if n=0 then 1 else 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [eCoeff_spec]
  change ec n 1 = _
  rw [ec_one]
  split <;> simp_all

lemma eSub_succ_congr (A C : ESeries) (n : ℕ)
    (h : ∀ j ≤ n, eCoeff j A=eCoeff j C) :
    eCoeff n (eSub A (eDeriv A))=eCoeff n (eSub C (eDeriv C)) := by
  rw [eSub,eSub,eCoeff_eMk,eCoeff_eMk,eSubCoeff,eSubCoeff]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [h i (by omega)]
  by_cases hz : i=0
  · simp [hz]
  · apply congrArg (fun z : ℤ => (n.choose i:ℤ)*eCoeff i C*z)
    apply eCoeff_congr_pow
    intro j hj
    rw [eDeriv,eDeriv,eCoeff_eMk,eCoeff_eMk]
    apply h
    omega

def aSeq (n : ℕ) : ℤ :=
  if _hn : n=0 then 1 else
    let T := eMk fun j => if _hj : j<n then aSeq j else 0
    eCoeff (n-1) (eSub T (eDeriv T))
termination_by n

def A : ESeries := eMk aSeq

lemma A_coeff (n : ℕ) : eCoeff n A=aSeq n := by rw [A,eCoeff_eMk]

lemma A_zero : eCoeff 0 A=1 := by
  rw [A_coeff,aSeq]
  simp

lemma A_equation : eDeriv A=eSub A (eDeriv A) := by
  apply eCoeff_ext
  intro n
  rw [eDeriv,eCoeff_eMk,A_coeff,aSeq,dite_eq_right (by omega : n+1≠0),Nat.add_sub_cancel]
  apply eSub_succ_congr
  intro j hj
  rw [eCoeff_eMk,dite_eq_left (by omega : j<n+1),A_coeff]

lemma exists_integral : hannaA232695IsSolution A.val := by
  constructor
  · have h := eCoeff_spec 0 A
    rw [A_zero] at h
    simpa [ec,coeff_zero_eq_constantCoeff_apply] using h.symm
  · calc
      derivative A.val = (eDeriv A).val := (eDeriv_spec A).symm
      _ = (eSub A (eDeriv A)).val := congrArg Subtype.val A_equation
      _ = _ := by rw [eSub_spec,eDeriv_spec]


lemma coeff_congr_pow_rat (P Q : PowerSeries ℚ) (n k : ℕ)
    (h : ∀ j ≤ n, coeff j P=coeff j Q) :
    coeff n (P^k)=coeff n (Q^k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro j hj
    rw [h (n-j) (by omega)]
    congr 1
    apply ih
    intro l hl
    exact h l (by have hh:=Finset.mem_range.mp hj; omega)

lemma solution_unique (P Q : PowerSeries ℚ)
    (hP : hannaA232695IsSolution P) (hQ : hannaA232695IsSolution Q) : P=Q := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hP.1,hQ.1]
    | succ n =>
      have h₁ := congrArg (ec n) hP.2
      have h₂ := congrArg (ec n) hQ.2
      rw [coeff_subst_exp] at h₁ h₂
      have he : ec n (derivative P)=ec n (derivative Q) := by
        rw [h₁,h₂]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hi_eq : ec i P=ec i Q := by simp [ec,ih i (by omega)]
        rw [hi_eq]
        by_cases hz : i=0
        · simp [hz]
        · apply congrArg (fun z : ℚ => (n.choose i:ℚ)*ec i Q*z)
          unfold ec
          congr 1
          apply coeff_congr_pow_rat
          intro j hj
          rw [coeff_derivative,coeff_derivative,ih _ (by omega)]
      unfold ec at he
      rw [coeff_derivative,coeff_derivative] at he
      exact mul_right_cancel₀ (by positivity : (n:ℚ)+1≠0) (mul_left_cancel₀ (by positivity : (n.factorial:ℚ)≠0) he)

end
end HannaPowers
