import BaseParity

open PowerSeries
namespace HannaPowers
noncomputable section

lemma prefix_mul (m : ℤ) (P Q R S : ESeries) (n : ℕ)
    (hP : ∀ j≤n, m∣eCoeff j P-eCoeff j R)
    (hQ : ∀ j≤n, m∣eCoeff j Q-eCoeff j S) :
    m∣eCoeff n (P*Q)-eCoeff n (R*S) := by
  rw [eCoeff_mul,eCoeff_mul,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he : (n.choose j:ℤ)*eCoeff j P*eCoeff (n-j) Q-
      (n.choose j:ℤ)*eCoeff j R*eCoeff (n-j) S =
    (n.choose j:ℤ)*((eCoeff j P-eCoeff j R)*eCoeff (n-j) Q+
      eCoeff j R*(eCoeff (n-j) Q-eCoeff (n-j) S)) := by ring
  rw [he]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (hP j (by omega)) _)
    (dvd_mul_of_dvd_right (hQ (n-j) (by omega)) _)) _

lemma prefix_pow (m : ℤ) (P Q : ESeries) (n k : ℕ)
    (h : ∀ j≤n, m∣eCoeff j P-eCoeff j Q) :
    m∣eCoeff n (P^k)-eCoeff n (Q^k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    apply prefix_mul
    · intro j hj
      exact ih j (fun l hl => h l (by omega))
    · exact h

lemma prefix_sub_deriv (m : ℤ) (P Q : ESeries) (n : ℕ)
    (h : ∀ j≤n, m∣eCoeff j P-eCoeff j Q) :
    m∣eCoeff n (eSub P (eDeriv P))-eCoeff n (eSub Q (eDeriv Q)) := by
  rw [eSub_coeff,eSub_coeff,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hp : m ∣ eCoeff (n-i) ((eDeriv P)^(5*i))-eCoeff (n-i) ((eDeriv Q)^(5*i)) := by
    by_cases hz : i=0
    · simp [hz]
    · apply prefix_pow
      intro j hj
      rw [eDeriv_coeff,eDeriv_coeff]
      exact h _ (by omega)
  have he : (n.choose i:ℤ)*eCoeff i P*eCoeff (n-i) ((eDeriv P)^(5*i)) -
      (n.choose i:ℤ)*eCoeff i Q*eCoeff (n-i) ((eDeriv Q)^(5*i)) =
      (n.choose i:ℤ)*((eCoeff i P-eCoeff i Q)*eCoeff (n-i) ((eDeriv P)^(5*i))+
        eCoeff i Q*(eCoeff (n-i) ((eDeriv P)^(5*i))-eCoeff (n-i) ((eDeriv Q)^(5*i)))) := by ring
  rw [he]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (h i (by omega)) _)
    (dvd_mul_of_dvd_right hp _)) _

lemma A_mod2 : congruent 2 A A0 := by
  rw [congruent_coeff]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [A_zero,A0_coeff,ite_eq_left (by decide : 0≤3),sub_self]; exact dvd_zero _
    | succ n =>
      have h := prefix_sub_deriv 2 A A0 n (fun j hj => ih j (by omega))
      have hb := (congruent_coeff _ _ _).mp base_equation n
      rw [← A_equation,eDeriv_coeff] at h
      change 2 ∣ eCoeff n (eDeriv A0)-eCoeff n (eSub A0 (eDeriv A0)) at hb
      rw [eDeriv_coeff] at hb
      have hn := dvd_sub h hb
      have he : (eCoeff (n+1) A-eCoeff n (eSub A0 (eDeriv A0))) -
          (eCoeff (n+1) A0-eCoeff n (eSub A0 (eDeriv A0))) =
          eCoeff (n+1) A-eCoeff (n+1) A0 := by ring
      rwa [he] at hn

lemma A_digit0 : digit A 0=A0 := by
  apply eCoeff_ext
  intro n
  rw [digit_coeff,pow_zero,Int.ediv_one,A0_coeff]
  have h := (congruent_coeff _ _ _).mp A_mod2 n
  rw [A0_coeff] at h
  split_ifs at * <;> omega

lemma A_one : eCoeff 1 A=1 := by
  have h := congrArg (eCoeff 0) A_equation
  rw [eDeriv_coeff,eSub_coeff] at h
  simpa [A_zero,eCoeff_one] using h

end
end HannaPowers
