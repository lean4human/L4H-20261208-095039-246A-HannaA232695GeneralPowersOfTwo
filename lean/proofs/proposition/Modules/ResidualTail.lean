import Boundary

open PowerSeries
namespace HannaPowers
noncomputable section

lemma simple_tail (k : ℕ) (hk : k>0)
    (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1)) :
    tailZero (k+1) (8*k) (simple (T k) (V k) (max 3 (8*(k-1)+1))) := by
  intro n hn
  rw [simple_coeff_high _ _ _ _ (T_bound k hk h) (by omega),oddPart_trunc,V,truncDigits,
    Finset.sum_mul]
  rw [map_sum]
  have hex : ∀ c : ℕ, eCoeff n (costTerm (c,oddPart (dA c)) * (∑ e ∈ Finset.range k, (((2:ℤ)^e:ℤ):ESeries)*digit (eDeriv A) e)) = ∑ e ∈ Finset.range k, eCoeff n (costTerm (c,oddPart (dA c))*(((2:ℤ)^e:ℤ):ESeries)*digit (eDeriv A) e) := by
    intro c
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [mul_assoc]
  simp only [hex]
  let f : ℕ → ℕ → ℤ := fun c e =>
    if c+e=k ∧ n=8*k+1 ∧ 0<c ∧ 0<e then
      (n.choose (8*c+1):ℤ)*eCoeff (8*c+1) (dA c)*eCoeff (8*e+1) (dA e) else 0
  have hterm : ∀ c∈Finset.range k, ∀ e∈Finset.range k,
      (2:ℤ)^(k+1) ∣ eCoeff n (costTerm (c,oddPart (dA c))*(((2:ℤ)^e:ℤ):ESeries)*digit (eDeriv A) e) -
        (2:ℤ)^k*f c e := by
    intro c hc e he
    have hc' := Finset.mem_range.mp hc
    have he' := Finset.mem_range.mp he
    have hh : costTerm (c,oddPart (dA c))*(((2:ℤ)^e:ℤ):ESeries)*digit (eDeriv A) e =
        costTerm (c+e,oddPart (dA c)*dV e) := by simp only [costTerm,dV,pow_add,Int.cast_mul]; ring
    rw [hh,costTerm,eCoeff_int_mul]
    by_cases hb : c+e≤k
    · have hbc := boundary_term k c e n hk hc' he' hn hb h
      change eCoeff n (oddPart (dA c)*dV e)=f c e at hbc
      rw [hbc]
      by_cases hce : c+e=k
      · rw [hce,sub_self]
        exact dvd_zero _
      · have hz : f c e=0 := by simp [f,hce]
        rw [hz,mul_zero,mul_zero,sub_self]
        exact dvd_zero _
    · have hz : f c e=0 := by simp [f,show c+e≠k by omega]
      rw [hz,mul_zero,sub_zero]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : k+1≤c+e)) _
  have hsum := Finset.dvd_sum (fun c hc => Finset.dvd_sum (fun e he => hterm c hc e he))
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hsum
  have hdiv : (2:ℤ) ∣ ∑ c ∈ Finset.range k, ∑ e ∈ Finset.range k,f c e := by
    by_cases hn1 : n=8*k+1
    · simp only [f,hn1,true_and]
      exact boundary_sum_zero k (fun c => eCoeff (8*c+1) (dA c))
    · simp [f,hn1]
  have hh : (2:ℤ)^(k+1) ∣ (2:ℤ)^k*(∑ c ∈ Finset.range k, ∑ e ∈ Finset.range k,f c e) := by
    rw [pow_succ]
    exact mul_dvd_mul_left _ hdiv
  have htot := dvd_add hsum hh
  simpa only [sub_add_cancel] using htot

lemma residual_tail (k : ℕ) (hk : k>0)
    (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1)) :
    tailZero (k+1) (8*k) (eSub (T k) (V k)-V k) := by
  have hW := W_residual k hk h
  have hS := simple_tail k hk h
  have hV : tailZero (k+1) (8*k) (-V k) := by
    intro n hn
    rw [map_neg]
    have he : eCoeff n (V k)=0 := by
      apply truncDigits_bound (P := eDeriv A) (k := k) (d := 8*k)
      · intro c hc
        have hh := V_bounds k h c hc
        apply bound_mono hh
        split_ifs <;> omega
      · exact hn
    rw [he,neg_zero]
    exact dvd_zero _
  have hsum := tailZero_add (tailZero_add hW hS) hV
  convert hsum using 1; ring

end
end HannaPowers
