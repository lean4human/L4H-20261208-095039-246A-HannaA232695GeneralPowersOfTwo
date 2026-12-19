import Filtration

open PowerSeries
namespace HannaPowers
noncomputable section

def digit (P : ESeries) (c : ℕ) : ESeries :=
  eMk fun n => (eCoeff n P / (2:ℤ)^c)%2

def truncDigits (P : ESeries) (k : ℕ) : ESeries :=
  ∑ c ∈ Finset.range k, (((2:ℤ)^c:ℤ):ESeries)*digit P c

lemma digit_coeff (P : ESeries) (c n : ℕ) :
    eCoeff n (digit P c)=(eCoeff n P / (2:ℤ)^c)%2 := by rw [digit,eCoeff_eMk]

lemma digit_bound {P : ESeries} {c d : ℕ} (h : tailZero (c+1) d P) :
    bound (digit P c) d := by
  intro n hn
  obtain ⟨z,hz⟩ := h n hn
  rw [digit_coeff,hz,pow_succ,mul_assoc,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by decide))]
  omega

lemma sum_digits_int (z : ℤ) (k : ℕ) :
    ∑ c ∈ Finset.range k, (2:ℤ)^c*((z/2^c)%2) = z%(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    let p := (2:ℤ)^k
    change z%p+p*((z/p)%2)=z%(p*2)
    have hp : 0<p := by positivity
    have hz := Int.emod_add_mul_ediv z p
    have hdiv := Int.emod_add_mul_ediv (z/p) 2
    have he : z = (z%p+p*((z/p)%2)) + (p*2)*((z/p)/2) := by linear_combination -hz - p*hdiv
    have hlt : 0 ≤ z%p+p*((z/p)%2) ∧ z%p+p*((z/p)%2)<p*2 := by
      have h₀ := Int.emod_nonneg z (ne_of_gt hp)
      have h₁ := Int.emod_lt_of_pos z hp
      have h₂ := Int.emod_nonneg (z/p) (by decide : (2:ℤ) ≠0)
      have h₃ := Int.emod_lt_of_pos (z/p) (by decide : (2:ℤ)>0)
      rcases (show (z/p)%2=0 ∨ (z/p)%2=1 by omega) with h|h <;> rw [h] <;> omega
    symm
    conv_lhs => rw [he]
    rw [Int.add_emod,Int.mul_emod_right,add_zero,Int.emod_emod]
    exact Int.emod_eq_of_lt hlt.1 hlt.2

lemma truncDigits_coeff (P : ESeries) (k n : ℕ) :
    eCoeff n (truncDigits P k)=eCoeff n P%(2:ℤ)^k := by
  rw [truncDigits,map_sum]
  simp only [eCoeff_int_mul,digit_coeff]
  exact sum_digits_int _ _

lemma truncDigits_congruent (P : ESeries) (k : ℕ) :
    congruent ((2:ℤ)^k) P (truncDigits P k) := by
  rw [congruent_coeff]
  intro n
  rw [truncDigits_coeff]
  refine ⟨eCoeff n P/(2:ℤ)^k,?_⟩
  have h := Int.emod_add_mul_ediv (eCoeff n P) ((2:ℤ)^k)
  omega

lemma truncDigits_bound {P : ESeries} {k d : ℕ}
    (h : ∀ c<k, bound (digit P c) d) :
    bound (truncDigits P k) d := by
  unfold truncDigits
  apply bound_sum
  intro i hi
  apply bound_int_mul
  exact h i (Finset.mem_range.mp hi)

lemma deriv_digit (P : ESeries) (c : ℕ) : eDeriv (digit P c)=digit (eDeriv P) c := by
  apply eCoeff_ext
  intro n
  rw [eDeriv,eCoeff_eMk,digit_coeff,digit_coeff,eDeriv,eCoeff_eMk]

lemma deriv_truncDigits (P : ESeries) (k : ℕ) : eDeriv (truncDigits P k)=truncDigits (eDeriv P) k := by
  apply eCoeff_ext
  intro n
  rw [eDeriv,eCoeff_eMk,truncDigits_coeff,truncDigits_coeff,eDeriv,eCoeff_eMk]

end
end HannaPowers
