import ResidualTail

open PowerSeries
namespace HannaPowers
noncomputable section

def correction (P Q J : ESeries) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i:ℤ)*eCoeff i P*
    (5*i:ℤ)*eCoeff (n-i) (Q^(5*i-1)*J)

lemma V_mod2 (k : ℕ) (hk : k>0) : congruent 2 (V k) V0 := by
  apply congruent_trans (congruent_symm (congruent_of_dvd (show (2:ℤ) ∣ 2^k from pow_dvd_pow _ (by omega : 1≤k)) (truncDigits_congruent (eDeriv A) k)))
  exact eDeriv_congr A_mod2

lemma T_mod2 (k : ℕ) (hk : k>0) : congruent 2 (T k) A0 := by
  apply congruent_trans (congruent_symm (congruent_of_dvd (show (2:ℤ) ∣ 2^k from pow_dvd_pow _ (by omega : 1≤k)) (truncDigits_congruent A k)))
  exact A_mod2

lemma correction_mod2 (k : ℕ) (hk : k>0) (J : ESeries) (n : ℕ) :
    (2:ℤ) ∣ correction (T k) (V k) J n -
      ∑ i ∈ Finset.range (n+1), if i=1 ∨ i=3 then (n.choose i:ℤ)*eCoeff (n-i) J else 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [sub_eq_zero]
  unfold correction
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hT := (congruent_coeff _ _ _).mp (T_mod2 k hk) i
  have hT' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hT
  push_cast at hT'
  rw [sub_eq_zero] at hT'
  push_cast
  rw [hT',A0_coeff]
  by_cases hpar : i%2=0
  · have hZ : (i:ZMod 2)=0 := by rw [← ZMod.natCast_mod i 2,hpar,Nat.cast_zero]
    have hi' : ¬(i=1 ∨ i=3) := by omega
    rw [hZ,mul_zero,mul_zero,zero_mul,ite_eq_right hi']
  · have hmod : (5*i-1)%2=0 := by omega
    have hv := congruent_trans (congruent_pow (V_mod2 k hk) (5*i-1))
      (pow_parity V0 (by rw [V0_coeff]; decide) (5*i-1))
    rw [ite_eq_left hmod] at hv
    have hj := (congruent_coeff _ _ _).mp (congruent_mul hv (congruent_refl 2 J)) (n-i)
    rw [one_mul] at hj
    have hJ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hj
    push_cast at hJ
    rw [sub_eq_zero] at hJ
    rw [hJ]
    have hI : (i:ZMod 2)=1 := by rw [← ZMod.natCast_mod i 2,show i%2=1 by omega,Nat.cast_one]
    rw [hI]
    have hi' : i≤3 ↔ i=1 ∨ i=3 := by omega
    by_cases hle : i≤3
    · rw [ite_eq_left hle,ite_eq_left (hi'.mp hle)]
      push_cast
      ring_nf
      have h5 : (5:ZMod 2)=1 := by decide
      rw [h5,mul_one]
    · rw [ite_eq_right hle,ite_eq_right (fun h => hle (hi'.mpr h))]
      simp

end
end HannaPowers

namespace HannaPowers

lemma correction_simplify (k : ℕ) (hk : k>0) (H : ESeries) (n : ℕ) (hn : n≥3) :
    (2:ℤ) ∣ correction (T k) (V k) (eDeriv H) n -
      ((n:ℤ)*eCoeff n H + if n%4=3 then eCoeff (n-2) H else 0) := by
  have h := correction_mod2 k hk (eDeriv H) n
  have hs :
      (∑ i ∈ Finset.range (n+1), if i=1 ∨ i=3 then (n.choose i:ℤ)*eCoeff (n-i) (eDeriv H) else 0) =
        (n:ℤ)*eCoeff n H+(n.choose 3:ℤ)*eCoeff (n-2) H := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 4≤n+1))]
    · simp only [Finset.sum_range_succ,Finset.sum_range_zero]
      norm_num [eDeriv_coeff]
      rw [show n-1+1=n by omega,show n-3+1=n-2 by omega]
    · intro i hi hnot
      rw [ite_eq_right (by simp only [Finset.mem_range] at hnot; omega : ¬(i=1 ∨ i=3))]
  rw [hs] at h
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=n) (k:=3)
  have hh : (n.choose 3)%2 = if n%4=3 then 1 else 0 := by
    unfold Nat.ModEq at hc
    norm_num at hc
    rw [hc,Nat.mul_mod]
    have hmod : n%2=0 ∨ n%2=1 := by omega
    rcases hmod with he|he
    · rw [he,zero_mul,Nat.zero_mod,ite_eq_right (by omega : n%4≠3)]
    · rw [he,one_mul,Nat.mod_mod]
      split_ifs <;> omega
  have hdiv : (2:ℤ) ∣ (n.choose 3:ℤ)*eCoeff (n-2) H -
      (if n%4=3 then eCoeff (n-2) H else 0) := by
    by_cases h3 : n%4=3
    · rw [ite_eq_left h3]
      have he : (n.choose 3:ℤ)*eCoeff (n-2) H-eCoeff (n-2) H =
          ((n.choose 3:ℤ)-1)*eCoeff (n-2) H := by ring
      rw [he]
      apply dvd_mul_of_dvd_left
      simp [h3] at hh
      omega
    · rw [ite_eq_right h3,sub_zero]
      apply dvd_mul_of_dvd_left
      simp [h3] at hh
      omega
  have hz := dvd_add h hdiv
  convert hz using 1; ring

end HannaPowers
