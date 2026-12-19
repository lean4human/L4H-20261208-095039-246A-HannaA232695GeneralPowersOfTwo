import SquareTerms

open PowerSeries
namespace HannaPowers
noncomputable section

lemma wTerm_tail (k c i e d : ℕ) (B Q : ESeries) (hk : k>0)
    (hc : i≤(if c=0 then 3 else 8*c+1))
    (hB : bound B (if e=0 then 2 else 8*e))
    (hQ : wGood (d,Q)) :
    tailZero (k+1) (8*k) (costTerm (c+e+d,eTerm i*B*Q)) := by
  have hd : d≥1 := hQ.1
  by_cases hcost : c+e+d≥k+1
  · exact costTerm_tail _ _ _ (Or.inl hcost)
  · by_cases hspecial : k=1 ∧ c=0 ∧ e=0 ∧ d=1 ∧ i=3
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hspecial
      intro n hn
      change (2:ℤ)^2 ∣ eCoeff n (((2:ℤ):ESeries)*(eTerm 3*B*Q))
      rw [eCoeff_int_mul,mul_assoc,eTerm_mul_coeff,ite_eq_left (by omega : 3≤n)]
      by_cases hn9 : n=9
      · subst n
        norm_num [show (9:ℕ).choose 3=84 by decide]
        exact ⟨42*eCoeff 6 (B*Q),by ring⟩
      · have hbound : bound (B*Q) 6 := bound_mul hB hQ.2.1
        rw [hbound (n-3) (by omega),mul_zero,mul_zero]
        exact dvd_zero _
    · apply costTerm_tail
      right
      have hh := bound_mul (bound_mul (eTerm_bound i) hB) hQ.2.1
      by_cases hd2 : 2≤d
      · have hh2 := bound_mul (bound_mul (eTerm_bound i) hB) (hQ.2.2 hd2)
        apply bound_mono hh2
        split_ifs at * <;> omega
      · apply bound_mono hh
        split_ifs at * <;> omega

lemma wList_term (L : List (ℕ×ESeries)) (hL : ∀ p∈L,wGood p)
    (k c i e : ℕ) (B : ESeries) (hk : k>0)
    (hc : i≤(if c=0 then 3 else 8*c+1))
    (hB : bound B (if e=0 then 2 else 8*e)) :
    tailZero (k+1) (8*k) (costTerm (c+e,eTerm i*B)*costList L) := by
  induction L with
  | nil => simp [costList,tailZero_zero]
  | cons p L ih =>
    change tailZero _ _ (costTerm (c+e,eTerm i*B)*(costTerm p+costList L))
    rw [mul_add,costTerm_mul]
    apply tailZero_add
    · exact wTerm_tail k c i e p.1 B p.2 hk hc hB (hL p (by simp))
    · exact ih (fun q hq => hL q (by simp [hq]))

lemma tailZero_nat_mul {k d : ℕ} {P : ESeries} (h : tailZero k d P) (r : ℕ) :
    tailZero k d ((r:ESeries)*P) := by
  intro n hn
  rw [← Int.cast_natCast,eCoeff_int_mul]
  exact dvd_mul_of_dvd_right (h n hn) _

lemma tailZero_int_mul {k d : ℕ} {P : ESeries} (h : tailZero k d P) (r : ℤ) :
    tailZero k d ((r:ESeries)*P) := by
  intro n hn
  rw [eCoeff_int_mul]
  exact dvd_mul_of_dvd_right (h n hn) _

lemma wPower_tail (L : List (ℕ×ESeries)) (hL : ∀ p∈L,wGood p)
    (k c i e r : ℕ) (B : ESeries) (hk : k>0) (hr : r>0)
    (hc : i≤(if c=0 then 3 else 8*c+1))
    (hB : bound B (if e=0 then 2 else 8*e)) :
    tailZero (k+1) (8*k) (costTerm (c+e,eTerm i*B)*(costList L)^r) := by
  rw [← costPower_spec]
  exact wList_term _ (costPower_good L hL r (by omega)) k c i e B hk hc hB

lemma wBinomial_tail (L : List (ℕ×ESeries)) (hL : ∀ p∈L,wGood p)
    (k c i e m : ℕ) (B : ESeries) (hk : k>0)
    (hc : i≤(if c=0 then 3 else 8*c+1))
    (hB : bound B (if e=0 then 2 else 8*e)) :
    tailZero (k+1) (8*k) (costTerm (c+e,eTerm i*B)*((1+costList L)^m-1)) := by
  rw [show 1+costList L=costList L+1 by ring,add_pow,Finset.sum_range_succ']
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,add_sub_cancel_right]
  rw [Finset.mul_sum]
  apply tailZero_sum
  intro j hj
  have he : costTerm (c+e,eTerm i*B)*((costList L)^(j+1)*(m.choose (j+1):ESeries)) =
      (m.choose (j+1):ESeries)*(costTerm (c+e,eTerm i*B)*(costList L)^(j+1)) := by ring
  rw [he]
  exact tailZero_nat_mul (wPower_tail L hL k c i e (j+1) B hk (by omega) hc hB) _

end
end HannaPowers
