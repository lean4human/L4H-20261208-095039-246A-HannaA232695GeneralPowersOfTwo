import Congruence

open PowerSeries
namespace HannaPowers
noncomputable section

lemma eSub_coeff (A B : ESeries) (n : ℕ) :
    eCoeff n (eSub A B)=∑ i ∈ Finset.range (n+1), (n.choose i:ℤ)*eCoeff i A*eCoeff (n-i) (B^(5*i)) := by
  rw [eSub,eCoeff_eMk,eSubCoeff]

lemma eSub_congr {m : ℤ} {A B C D : ESeries} (hA : congruent m A C) (hB : congruent m B D) :
    congruent m (eSub A B) (eSub C D) := by
  rw [congruent_coeff] at *
  intro n
  rw [eSub_coeff,eSub_coeff,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have hpow := (congruent_coeff _ _ _).mp (congruent_pow ((congruent_coeff _ _ _).mpr hB) (5*i)) (n-i)
  have he : (n.choose i:ℤ)*eCoeff i A*eCoeff (n-i) (B^(5*i))-
      (n.choose i:ℤ)*eCoeff i C*eCoeff (n-i) (D^(5*i)) =
      (n.choose i:ℤ)*((eCoeff i A-eCoeff i C)*eCoeff (n-i) (B^(5*i))+
        eCoeff i C*(eCoeff (n-i) (B^(5*i))-eCoeff (n-i) (D^(5*i)))) := by ring
  rw [he]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (hA i) _) (dvd_mul_of_dvd_right hpow _)) _

lemma eDeriv_congr {m : ℤ} {A B : ESeries} (h : congruent m A B) :
    congruent m (eDeriv A) (eDeriv B) := by
  rw [congruent_coeff] at *
  intro n
  rw [eDeriv,eDeriv,eCoeff_eMk,eCoeff_eMk]
  exact h (n+1)

lemma eSub_finite (A B : ESeries) (d : ℕ) (hA : bound A d) :
    eSub A B = ∑ i ∈ Finset.range (d+1), (eCoeff i A:ESeries)*eTerm i*B^(5*i) := by
  apply eCoeff_ext
  intro n
  rw [eSub_coeff,map_sum]
  have hterm (i : ℕ) : eCoeff n ((eCoeff i A:ESeries)*eTerm i*B^(5*i)) =
      if i≤n then (n.choose i:ℤ)*eCoeff i A*eCoeff (n-i) (B^(5*i)) else 0 := by
    rw [mul_assoc,eCoeff_int_mul,eTerm_mul_coeff,mul_ite,mul_zero]
    split <;> ring
  simp only [hterm]
  by_cases h : n≤d
  · rw [← Finset.sum_filter]
    have he : (Finset.range (d+1)).filter (fun i => i≤n)=Finset.range (n+1) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [he]
  · rw [← Finset.sum_filter]
    have he : (Finset.range (d+1)).filter (fun i => i≤n)=Finset.range (d+1) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [he]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d+1≤n+1))]
    intro i hi hid
    have hdi : d < i := by
      simp only [Finset.mem_range] at hid
      omega
    rw [hA i hdi,mul_zero,zero_mul]

end
end HannaPowers
