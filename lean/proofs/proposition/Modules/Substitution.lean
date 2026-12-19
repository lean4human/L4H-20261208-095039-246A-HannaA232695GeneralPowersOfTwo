import Hurwitz

open PowerSeries
namespace HannaPowers
noncomputable section

def eSubCoeff (a : ℕ → ℤ) (B : ESeries) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i:ℤ)*a i*eCoeff (n-i) (B^(5*i))

lemma coeff_subst_exp (A B : PowerSeries ℚ) (n : ℕ) :
    ec n (A.subst (X*B^5)) =
      ∑ i ∈ Finset.range (n+1), (n.choose i:ℚ)*ec i A*ec (n-i) (B^(5*i)) := by
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (X*B^5)=0 by simp)
  rw [ec,coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [mul_pow,← pow_mul,coeff_X_pow_mul' _ _ _,ite_eq_left hi']
    have h : (n.choose i:ℚ)*(i.factorial:ℚ)*((n-i).factorial:ℚ)=(n.factorial:ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    simp only [ec]
    linear_combination -h*coeff i A*coeff (n-i) (B^(5*i))
  · intro i hi
    by_contra hh
    have hni : ¬ i≤n := by
      exact fun hle => hh (by simpa using Nat.lt_succ_of_le hle)
    have hz : coeff n ((X*B^5)^i)=0 := by
      rw [mul_pow,coeff_X_pow_mul' _ _ _,ite_eq_right hni]
    exact hi (by simp [hz])

def eSub (A B : ESeries) : ESeries := eMk fun n => eSubCoeff (fun i => eCoeff i A) B n

lemma eSub_spec (A B : ESeries) : (eSub A B).val = A.val.subst (X*B.val^5) := by
  ext n
  have h := eCoeff_spec n (eSub A B)
  rw [eSub,eCoeff_eMk,eSubCoeff] at h
  push_cast at h
  simp only [eCoeff_spec] at h
  have hs := coeff_subst_exp A.val B.val n
  change ec n _ = _ at hs
  simp only [Subring.coe_pow] at h
  have he : ec n (eSub A B).val = ec n (A.val.subst (X*B.val^5)) := h.symm.trans hs.symm
  unfold ec at he
  exact mul_left_cancel₀ (by positivity : (n.factorial:ℚ)≠0) he

end
end HannaPowers
