import Linearization

open PowerSeries
namespace HannaPowers
noncomputable section

def A0 : ESeries := eMk fun n => if n≤3 then 1 else 0
def V0 : ESeries := eDeriv A0

lemma A0_coeff (n : ℕ) : eCoeff n A0=if n≤3 then 1 else 0 := by rw [A0,eCoeff_eMk]
lemma V0_coeff (n : ℕ) : eCoeff n V0=if n≤2 then 1 else 0 := by
  rw [V0,eDeriv_coeff,A0_coeff]
  split_ifs <;> omega

lemma A0_bound : bound A0 3 := by intro n hn; rw [A0_coeff,ite_eq_right (by omega)]
lemma V0_bound : bound V0 2 := by intro n hn; rw [V0_coeff,ite_eq_right (by omega)]

lemma pow_parity (P : ESeries) (hP : eCoeff 0 P=1) (m : ℕ) :
    congruent 2 (P^m) (if m%2=0 then 1 else P) := by
  by_cases h : m%2=0
  · rw [ite_eq_left h]
    obtain ⟨k,hk⟩ : ∃ k, m=2*k := ⟨m/2,by omega⟩
    rw [hk,pow_mul]
    simpa using congruent_pow (square_congruent P hP) k
  · rw [ite_eq_right h]
    obtain ⟨k,hk⟩ : ∃ k, m=2*k+1 := ⟨m/2,by omega⟩
    rw [hk,pow_succ,pow_mul]
    have hh := congruent_pow (square_congruent P hP) k
    simpa using congruent_mul hh (congruent_refl 2 P)

lemma paritySub (H : ESeries) (n : ℕ) :
    (2:ℤ) ∣ eCoeff n (eSub H V0) -
      ∑ i ∈ Finset.range (n+1), (n.choose i:ℤ)*eCoeff i H*
        eCoeff (n-i) (if i%2=0 then 1 else V0) := by
  rw [eSub_coeff,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have h := pow_parity V0 (by rw [V0_coeff]; decide) (5*i)
  have hmod : (5*i)%2=i%2 := by omega
  rw [hmod] at h
  have hr := (congruent_coeff _ _ _).mp h (n-i)
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right hr _

lemma paritySub_simplify (H : ESeries) (n : ℕ) :
    (2:ℤ) ∣ eCoeff n (eSub H V0) -
      (eCoeff n H + if n%4=3 then eCoeff (n-2) H else 0) := by
  have h := paritySub H n
  -- Reduce the finite sum to the three possible shifts.
  let f : ℕ → ℤ := fun j => (n.choose (n-j):ℤ)*eCoeff (n-j) H*
        eCoeff j (if (n-j)%2=0 then 1 else V0)
  rw [← Finset.sum_range_reflect] at h
  have hreflect : (∑ j ∈ Finset.range (n+1), (n.choose (n+1-1-j):ℤ)*eCoeff (n+1-1-j) H*eCoeff (n-(n+1-1-j)) (if (n+1-1-j)%2=0 then 1 else V0)) = ∑ j ∈ Finset.range (n+1), f j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hle := Finset.mem_range.mp hj
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self (by omega : j≤n)]
  rw [hreflect] at h
  have hf0 : f 0=eCoeff n H := by
    dsimp [f]
    simp only [Nat.choose_self]
    split <;> simp [eCoeff_one,V0_coeff]
  have hf_gt (j : ℕ) (hj : j>2) : f j=0 := by
    dsimp [f]
    split <;> simp [eCoeff_one,V0_coeff,show j≠0 by omega,show ¬j≤2 by omega]
  have hf1 : 2 ∣ f 1 := by
    dsimp [f]
    by_cases hn : (n-1)%2=0
    · simp [hn,eCoeff_one]
    · rw [ite_eq_right hn,V0_coeff,ite_eq_left (by decide : 1≤2),mul_one]
      by_cases hz : n=0
      · subst n; simp at hn
      · rw [Nat.choose_symm (show 1≤n by omega),Nat.choose_one_right]
        exact dvd_mul_of_dvd_left (by omega : (2:ℤ) ∣ (n:ℤ)) _
  have hf2 : (2:ℤ) ∣ f 2 - (if n%4=3 then eCoeff (n-2) H else 0) := by
    dsimp [f]
    by_cases hpar : (n-2)%2=0
    · rw [ite_eq_left hpar,eCoeff_one,ite_eq_right (by decide : (2:ℕ)≠0),mul_zero,
        ite_eq_right (by omega : n%4≠3),sub_zero]
      exact dvd_zero _
    · rw [ite_eq_right hpar,V0_coeff,ite_eq_left (by decide : 2≤2),mul_one]
      have hn : 2≤n := by omega
      rw [Nat.choose_symm hn]
      have hp : (n.choose 2)%2 = if n%4=3 then 1 else 0 := by
        have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=n) (k:=2)
        have h1 : (n%2).choose (2%2)=1 := by simp
        rw [h1,one_mul] at hh
        have hh2 : (n/2).choose (2/2) = n/2 := by simp
        rw [hh2] at hh
        unfold Nat.ModEq at hh
        rw [hh]
        split <;> omega
      by_cases hn4 : n%4=3
      · rw [ite_eq_left hn4]
        have hmul : (n.choose 2:ℤ)*eCoeff (n-2) H-eCoeff (n-2) H=((n.choose 2:ℤ)-1)*eCoeff (n-2) H := by ring
        rw [hmul]
        exact dvd_mul_of_dvd_left (by simp [hn4] at hp; omega) _
      · rw [ite_eq_right hn4,sub_zero]
        exact dvd_mul_of_dvd_left (by simp [hn4] at hp; omega) _
  by_cases hbig : 2≤n
  · have hsum : ∑ j ∈ Finset.range (n+1), f j = f 0+f 1+f 2 := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : 3≤n+1))]
      · simp [Finset.sum_range_succ]
      · intro j hj hnot
        apply hf_gt
        simp only [Finset.mem_range] at hnot
        omega
    rw [hsum,hf0] at h
    have hh := dvd_add h (dvd_add hf1 hf2)
    convert hh using 1; ring
  · interval_cases n
    · have hs : ∑ j ∈ Finset.range (0+1), f j = f 0 := by simp
      rw [hs,hf0] at h
      simpa using h
    · have hs : ∑ j ∈ Finset.range (1+1), f j = f 0+f 1 := by simp [Finset.sum_range_succ]
      rw [hs,hf0] at h
      have hh := dvd_add h hf1
      norm_num at *
      convert hh using 1; ring


lemma base_equation : congruent 2 (eDeriv A0) (eSub A0 V0) := by
  rw [congruent_coeff]
  intro n
  have h := paritySub_simplify A0 n
  have h₀ : (eCoeff n A0 + if n%4=3 then eCoeff (n-2) A0 else 0) -
      (if n≤2 then 1 else 0) = 0 ∨
      (eCoeff n A0 + if n%4=3 then eCoeff (n-2) A0 else 0) -
      (if n≤2 then 1 else 0) = 2 := by
    simp only [A0_coeff]
    split_ifs <;> omega
  have hdiv : (2:ℤ) ∣ (eCoeff n A0 + if n%4=3 then eCoeff (n-2) A0 else 0) -
      (if n≤2 then 1 else 0) := by
    rcases h₀ with h₀|h₀ <;> rw [h₀]
    · exact dvd_zero _
  have hh := dvd_add h hdiv
  have he : eCoeff n (eSub A0 V0) -
      (eCoeff n A0 + if n%4=3 then eCoeff (n-2) A0 else 0) +
      ((eCoeff n A0 + if n%4=3 then eCoeff (n-2) A0 else 0) - (if n≤2 then 1 else 0)) =
      eCoeff n (eSub A0 V0) - (if n≤2 then 1 else 0) := by ring
  rw [he] at hh
  rw [show eCoeff n (eDeriv A0)=(if n≤2 then (1:ℤ) else 0) from V0_coeff n]
  have hn := dvd_neg.mpr hh
  rwa [neg_sub] at hn

end
end HannaPowers
