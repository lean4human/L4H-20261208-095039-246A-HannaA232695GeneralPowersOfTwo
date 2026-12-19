import Residual

open PowerSeries
namespace HannaPowers
noncomputable section

def oddPart (P : ESeries) : ESeries := eMk fun n => if n%2=1 then eCoeff n P else 0

lemma oddPart_coeff (P : ESeries) (n : ℕ) :
    eCoeff n (oddPart P)=if n%2=1 then eCoeff n P else 0 := by rw [oddPart,eCoeff_eMk]

lemma oddPart_bound {P : ESeries} {d : ℕ} (h : bound P d) : bound (oddPart P) d := by
  intro n hn
  rw [oddPart_coeff,h n hn]
  simp

lemma oddPart_trunc (k : ℕ) :
    oddPart (T k)=∑ c ∈ Finset.range k,costTerm (c,oddPart (dA c)) := by
  apply eCoeff_ext
  intro n
  rw [oddPart_coeff,map_sum,T,truncDigits,map_sum]
  simp only [costTerm,eCoeff_int_mul,oddPart_coeff,dA]
  split <;> simp

lemma simple_coeff_high (P Q : ESeries) (d n : ℕ) (hP : bound P d) (hn : n>d) :
    eCoeff n (simple P Q d)=eCoeff n (oddPart P*Q) := by
  rw [simple,map_sum,eCoeff_mul]
  have he : (∑ i ∈ Finset.range (d+1), eCoeff n ((eCoeff i P:ESeries)*eTerm i*(if i%2=0 then 1 else Q))) =
      ∑ i ∈ Finset.range (d+1), (n.choose i:ℤ)*eCoeff i (oddPart P)*eCoeff (n-i) Q := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [mul_assoc,eCoeff_int_mul,eTerm_mul_coeff,ite_eq_left (by omega : i≤n),oddPart_coeff]
    by_cases h : i%2=0
    · rw [ite_eq_left h,eCoeff_one,ite_eq_right (by omega : n-i≠0),ite_eq_right (by omega : i%2≠1),mul_zero,mul_zero,zero_mul]
    · rw [ite_eq_right h,ite_eq_left (by omega : i%2=1)]
      ring
  rw [he,← Finset.sum_subset (Finset.range_mono (by omega : d+1≤n+1))]
  intro i hi hnid
  have hid : d < i := by simp only [Finset.mem_range] at hnid; omega
  rw [oddPart_bound hP i hid,mul_zero,zero_mul]

lemma digit_A_bound (k c : ℕ) (hc : c<k)
    (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1)) :
    bound (dA c) (if c=0 then 3 else 8*c+1) := by
  by_cases hz : c=0
  · subst c
    simpa [dA,A_digit0] using A0_bound
  · rw [ite_eq_right hz]
    exact h c (by omega) hc

lemma boundary_term (k c e n : ℕ) (_hk : k>0) (hc : c<k) (he : e<k) (hn : n>8*k) (hbudget : c+e≤k)
    (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1)) :
    eCoeff n (oddPart (dA c)*dV e)=
      if c+e=k ∧ n=8*k+1 ∧ 0<c ∧ 0<e then
        (n.choose (8*c+1):ℤ)*eCoeff (8*c+1) (dA c)*eCoeff (8*e+1) (dA e)
      else 0 := by
  by_cases hc0 : c=0
  · subst c
    have hb := bound_mul (oddPart_bound (digit_A_bound k 0 hc h)) (V_bounds k h e he)
    rw [ite_eq_right (by omega : ¬(0+e=k ∧ n=8*k+1 ∧ 0<0 ∧ 0<e))]
    apply hb
    split_ifs <;> omega
  · by_cases he0 : e=0
    · subst e
      have hb := bound_mul (oddPart_bound (digit_A_bound k c hc h)) (V_bounds k h 0 he)
      rw [ite_eq_right (by omega : ¬(c+0=k ∧ n=8*k+1 ∧ 0<c ∧ 0<0))]
      apply hb
      split_ifs <;> omega
    · by_cases hcost : c+e<k
      · have hb := bound_mul (oddPart_bound (digit_A_bound k c hc h)) (V_bounds k h e he)
        rw [ite_eq_right (by omega : ¬(c+e=k ∧ n=8*k+1 ∧ 0<c ∧ 0<e))]
        apply hb
        simp [hc0,he0]
        omega
      · by_cases hsum : c+e=k
        · by_cases hn1 : n=8*k+1
          · rw [ite_eq_left ⟨hsum,hn1,by omega,by omega⟩,eCoeff_mul,Finset.sum_eq_single (8*c+1)]
            · rw [oddPart_coeff,ite_eq_left (by omega : (8*c+1)%2=1),
                show n-(8*c+1)=8*e by omega,dV,← deriv_digit,eDeriv_coeff,← show digit A e=dA e from rfl]
            · intro i hi hi'
              have hb1 := oddPart_bound (h c (by omega) hc)
              have hb2 := dV_bound e (by omega) (h e (by omega) he)
              by_cases hh : i>8*c+1
              · rw [hb1 i hh,mul_zero,zero_mul]
              · rw [hb2 (n-i) (by omega),mul_zero]
            · intro hno
              exact (hno (Finset.mem_range.mpr (by omega))).elim
          · rw [ite_eq_right (by omega : ¬(c+e=k ∧ n=8*k+1 ∧ 0<c ∧ 0<e))]
            exact bound_mul (oddPart_bound (h c (by omega) hc))
              (dV_bound e (by omega) (h e (by omega) he)) n (by omega)
        · -- This case is intentionally excluded in the summation by its explicit power of two.
          omega

end
end HannaPowers

namespace HannaPowers

lemma boundary_choose (k c : ℕ) :
    ((8*k+1).choose (8*c+1):ZMod 2)=(k.choose c:ZMod 2) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div (p:=2) (n:=8*k+1) (k:=8*c+1)
  have h1 : (8*k+1)%2=1 := by omega
  have h2 : (8*c+1)%2=1 := by omega
  have h3 : (8*k+1)/2=4*k := by omega
  have h4 : (8*c+1)/2=4*c := by omega
  rw [h1,h2,h3,h4,Nat.choose_self,Nat.cast_one,one_mul] at h
  have hh := Choose.choose_pow_mul_pow_mul_modEq_choose (p:=2) (k:=2) (a:=k) (b:=c)
  norm_num at hh
  have he := h.trans hh
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr he

lemma central_choose_even (c : ℕ) (hc : c>0) : ((2*c).choose c:ZMod 2)=0 := by
  have he : (2*c).choose c=2*((2*c-1).choose (c-1)) := by
    obtain ⟨j,rfl⟩ : ∃ j, c=j+1 := ⟨c-1,by omega⟩
    rw [show 2*(j+1)=2*j+1+1 by omega,Nat.choose_succ_succ]
    rw [← Nat.choose_symm (show j+1≤2*j+1 by omega)]
    rw [show 2*j+1-(j+1)=j by omega]
    simp only [Nat.add_sub_cancel]
    omega
  rw [he,Nat.cast_mul,show ((2:ℕ):ZMod 2)=0 by decide,zero_mul]

lemma boundary_sum_zero (k : ℕ) (u : ℕ→ℤ) :
    (2:ℤ) ∣ ∑ c ∈ Finset.range k, ∑ e ∈ Finset.range k,
      if c+e=k ∧ 0<c ∧ 0<e then ((8*k+1).choose (8*c+1):ℤ)*u c*u e else 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [← Finset.sum_product']
  apply Finset.sum_involution (g := fun p _ => (p.2,p.1))
  · intro p hp
    split_ifs with h₁ h₂ h₂
    · have hsym : k.choose p.1=k.choose p.2 := by
        rw [← show k-p.1=p.2 by omega,Nat.choose_symm (by omega : p.1≤k)]
      push_cast
      rw [boundary_choose,boundary_choose,hsym]
      have hh : (∀ z : ZMod 2, z+z=0) := by decide
      convert hh ((k.choose p.2:ZMod 2)*u p.1*u p.2) using 1; ring
    · omega
    · omega
    · simp
  · intro p hp hne hfix
    apply hne
    have h : p.1=p.2 := by simpa using (congrArg Prod.fst hfix).symm
    by_cases hc : p.1+p.2=k ∧ 0<p.1 ∧ 0<p.2
    · rw [ite_eq_left hc]
      rw [boundary_choose,show k=2*p.1 by omega,central_choose_even _ (by omega),zero_mul,zero_mul]
    · rw [ite_eq_right hc]
  · intro p hp
    simp only [Finset.mem_product] at *
    exact ⟨hp.2,hp.1⟩
  · intro p hp
    cases p
    rfl

end HannaPowers
