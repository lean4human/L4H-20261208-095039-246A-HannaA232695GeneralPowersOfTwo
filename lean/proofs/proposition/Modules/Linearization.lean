import Digits

open PowerSeries
namespace HannaPowers
noncomputable section

lemma eDeriv_coeff (P : ESeries) (n : ℕ) : eCoeff n (eDeriv P)=eCoeff (n+1) P := by
  rw [eDeriv,eCoeff_eMk]

lemma eDeriv_add (P Q : ESeries) : eDeriv (P+Q)=eDeriv P+eDeriv Q := by
  apply eCoeff_ext
  intro n
  rw [eDeriv_coeff,map_add,map_add,eDeriv_coeff,eDeriv_coeff]

lemma eDeriv_int_mul (z : ℤ) (P : ESeries) :
    eDeriv ((z:ESeries)*P)=(z:ESeries)*eDeriv P := by
  apply eCoeff_ext
  intro n
  rw [eDeriv_coeff,eCoeff_int_mul,eCoeff_int_mul,eDeriv_coeff]

lemma linear_pow (B J : ESeries) (c : ℤ) (m : ℕ) :
    congruent (c*c) ((B+(c:ESeries)*J)^m)
      (B^m+(c:ESeries)*(m:ESeries)*B^(m-1)*J) := by
  unfold congruent
  cases m with
  | zero => simp
  | succ m =>
    rw [add_comm B,add_pow]
    rw [Finset.sum_range_succ' (n := m+1)]
    rw [Finset.sum_range_succ' (n := m)]
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
      Nat.succ_sub_succ_eq_sub,Nat.zero_add]
    simp only [pow_one,Nat.choose_one_right]
    have he : (∑ x ∈ Finset.range m, ((c:ESeries)*J)^(x+1+1)*B^(m-(x+1))*
        ((m+1).choose (x+1+1):ESeries)) +
        ((c:ESeries)*J)*B^m*((m+1:ℕ):ESeries)+B^(m+1) -
        (B^(m+1)+(c:ESeries)*((m+1:ℕ):ESeries)*B^m*J) =
        ∑ x ∈ Finset.range m, ((c:ESeries)*J)^(x+1+1)*B^(m-(x+1))*
        ((m+1).choose (x+1+1):ESeries) := by ring
    rw [he]
    apply Finset.dvd_sum
    intro i hi
    rw [Int.cast_mul,mul_pow,pow_succ,pow_succ]
    exact ⟨(c:ESeries)^i*J^(i+1+1)*B^(m-(i+1))*((m+1).choose (i+1+1):ESeries), by ring⟩


lemma eSub_add_left (P Q B : ESeries) : eSub (P+Q) B=eSub P B+eSub Q B := by
  apply eCoeff_ext
  intro n
  rw [map_add,eSub_coeff,eSub_coeff,eSub_coeff,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_add]
  ring

lemma eSub_int_mul_left (z : ℤ) (P B : ESeries) :
    eSub ((z:ESeries)*P) B=(z:ESeries)*eSub P B := by
  apply eCoeff_ext
  intro n
  rw [eCoeff_int_mul,eSub_coeff,eSub_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eCoeff_int_mul]
  ring

lemma congruent_of_dvd {m l : ℤ} {P Q : ESeries} (h : m∣l) (hh : congruent l P Q) :
    congruent m P Q := by
  unfold congruent at *
  obtain ⟨z,hz⟩ := h
  exact dvd_trans (show (m:ESeries)∣(l:ESeries) from ⟨(z:ESeries),by rw [← Int.cast_mul,hz]⟩) hh

lemma congruent_sum {ι : Type*} (s : Finset ι) {m : ℤ} (P Q : ι → ESeries)
    (h : ∀ i∈s, congruent m (P i) (Q i)) :
    congruent m (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  unfold congruent at *
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum h

lemma congruent_scaled {m c : ℤ} {P Q : ESeries} (h : congruent m P Q) :
    congruent (c*m) ((c:ESeries)*P) ((c:ESeries)*Q) := by
  unfold congruent at *
  rw [← mul_sub]
  obtain ⟨S,hS⟩ := h
  refine ⟨S,?_⟩
  rw [hS,Int.cast_mul]
  ring

lemma congruent_add_scaled {m : ℤ} (P J : ESeries) :
    congruent m (P+(m:ESeries)*J) P := by
  unfold congruent
  rw [add_comm P,add_sub_cancel_right]
  exact dvd_mul_right _ _

lemma linearization (T H V J : ESeries) (c : ℤ) (hc : 2∣c) :
    congruent (c*2) (eSub (T+(c:ESeries)*H) (V+(c:ESeries)*J))
      (eSub T V+(c:ESeries)*eSub H V +
        eMk (fun n => c*∑ i ∈ Finset.range (n+1), (n.choose i:ℤ)*eCoeff i T*
          (5*i:ℤ)*eCoeff (n-i) (V^(5*i-1)*J))) := by
  rw [eSub_add_left,eSub_int_mul_left]
  apply congruent_trans (congruent_add (congruent_refl _ _) (congruent_scaled
      (eSub_congr (congruent_refl _ _) (congruent_of_dvd hc (congruent_add_scaled V J)))))
  rw [add_assoc,add_comm ((c:ESeries)*eSub H V),← add_assoc]
  apply congruent_add _ (congruent_refl _ _)
  rw [congruent_coeff]
  intro n
  rw [eSub_coeff,map_add,eSub_coeff,eCoeff_eMk,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have hh := (congruent_coeff _ _ _).mp ((congruent_of_dvd (show c*2 ∣ c*c from
      mul_dvd_mul_left c hc)) (linear_pow V J c (5*i))) (n-i)
  have he : eCoeff (n-i) (V^(5*i)+(c:ESeries)*((5*i:ℕ):ESeries)*V^(5*i-1)*J) =
      eCoeff (n-i) (V^(5*i))+ c*(5*i:ℤ)*eCoeff (n-i) (V^(5*i-1)*J) := by
    rw [map_add]
    congr 1
    rw [show (c:ESeries)*((5*i:ℕ):ESeries)*V^(5*i-1)*J = (c:ESeries)*(((5*i:ℕ):ESeries)*(V^(5*i-1)*J)) by ring,← Int.cast_natCast,
      eCoeff_int_mul,eCoeff_int_mul]
    push_cast
    ring
  rw [he] at hh
  have he' : (n.choose i:ℤ)*eCoeff i T*eCoeff (n-i) ((V+(c:ESeries)*J)^(5*i)) -
      ((n.choose i:ℤ)*eCoeff i T*eCoeff (n-i) (V^(5*i))+
       c*((n.choose i:ℤ)*eCoeff i T*(5*i:ℤ)*eCoeff (n-i) (V^(5*i-1)*J))) =
      ((n.choose i:ℤ)*eCoeff i T)*
       (eCoeff (n-i) ((V+(c:ESeries)*J)^(5*i))-
        (eCoeff (n-i) (V^(5*i))+ c*(5*i:ℤ)*eCoeff (n-i) (V^(5*i-1)*J))) := by ring
  rw [he']
  exact dvd_mul_of_dvd_right hh _

end
end HannaPowers
