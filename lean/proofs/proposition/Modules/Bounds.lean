import Existence

open PowerSeries
namespace HannaPowers
noncomputable section

def bound (A : ESeries) (d : ℕ) := ∀ n>d, eCoeff n A=0

lemma eCoeff_int_mul (n : ℕ) (z : ℤ) (A : ESeries) :
    eCoeff n ((z:ESeries)*A)=z*eCoeff n A := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [eCoeff_spec,eCoeff_spec]
  change ec n ((z:PowerSeries ℚ)*A.val)=_
  rw [ec,coeff_intCast_mul,ec]
  ring

lemma eCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → ESeries) (n : ℕ) :
    eCoeff n (∑ i ∈ s, f i)=∑ i ∈ s, eCoeff n (f i) := by
  rw [map_sum]

lemma bound_zero (d : ℕ) : bound 0 d := by intro n hn; rw [map_zero]

lemma bound_one : bound 1 0 := by
  intro n hn
  rw [eCoeff_one,ite_eq_right (by omega : n≠0)]

lemma bound_mono {A : ESeries} {d e : ℕ} (h : bound A d) (he : d≤e) : bound A e :=
  fun n hn => h n (by omega)

lemma bound_add {A B : ESeries} {d e : ℕ} (hA : bound A d) (hB : bound B e) :
    bound (A+B) (max d e) := by
  intro n hn
  rw [map_add,hA n (by omega),hB n (by omega),add_zero]

lemma bound_mul {A B : ESeries} {d e : ℕ} (hA : bound A d) (hB : bound B e) :
    bound (A*B) (d+e) := by
  intro n hn
  rw [eCoeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases h : i>d
  · rw [hA i h,mul_zero,zero_mul]
  · rw [hB (n-i) (by omega),mul_zero]

lemma bound_int_mul (z : ℤ) {A : ESeries} {d : ℕ} (h : bound A d) :
    bound ((z:ESeries)*A) d := by
  intro n hn
  rw [eCoeff_int_mul,h n hn,mul_zero]

lemma bound_pow {A : ESeries} {d : ℕ} (h : bound A d) (k : ℕ) : bound (A^k) (d*k) := by
  induction k with
  | zero => simpa using bound_one
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ]
    exact bound_mul ih h

lemma bound_sum {ι : Type*} (s : Finset ι) (f : ι → ESeries) (d : ℕ)
    (h : ∀ i∈s, bound (f i) d) : bound (∑ i ∈ s, f i) d := by
  intro n hn
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i hi => h i hi n hn)

def eTerm (i : ℕ) : ESeries := eMk fun n => if n=i then 1 else 0

lemma eTerm_coeff (n i : ℕ) : eCoeff n (eTerm i) = if n=i then 1 else 0 := by
  rw [eTerm,eCoeff_eMk]

lemma eTerm_bound (i : ℕ) : bound (eTerm i) i := by
  intro n hn
  rw [eTerm_coeff,ite_eq_right (by omega : n≠i)]

lemma eTerm_mul_coeff (A : ESeries) (n i : ℕ) :
    eCoeff n (eTerm i*A)=if i≤n then (n.choose i:ℤ)*eCoeff (n-i) A else 0 := by
  rw [eCoeff_mul]
  simp only [eTerm_coeff,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range,Nat.lt_succ_iff]

lemma int_dvd_iff (z : ℤ) (A : ESeries) :
    (z:ESeries) ∣ A ↔ ∀ n, z ∣ eCoeff n A := by
  constructor
  · rintro ⟨B,rfl⟩ n
    rw [eCoeff_int_mul]
    exact dvd_mul_right _ _
  · intro h
    choose b hb using h
    refine ⟨eMk b,?_⟩
    apply eCoeff_ext
    intro n
    rw [eCoeff_int_mul,eCoeff_eMk,hb]

end
end HannaPowers
