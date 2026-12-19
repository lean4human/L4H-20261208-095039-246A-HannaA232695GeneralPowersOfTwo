import WTail

open PowerSeries
namespace HannaPowers
noncomputable section

def dA (c : ℕ) := digit A c
def dV (c : ℕ) := digit (eDeriv A) c
def T (k : ℕ) := truncDigits A k
def V (k : ℕ) := truncDigits (eDeriv A) k

lemma dV_bound (c : ℕ) ( _hc : c>0) (h : bound (dA c) (8*c+1)) :
    bound (dV c) (8*c) := by
  intro n hn
  rw [dV,← deriv_digit,eDeriv_coeff]
  exact h (n+1) (by omega)

lemma dV_zero : dV 0=V0 := by rw [dV,← deriv_digit,A_digit0,V0]

lemma dV_const (c : ℕ) (hc : c>0) : eCoeff 0 (dV c)=0 := by
  rw [dV,digit_coeff,eDeriv_coeff,A_one]
  have hp : (2:ℤ)^c>1 := by
    obtain ⟨r,rfl⟩ : ∃ r, c=r+1 := ⟨c-1,by omega⟩
    rw [pow_succ]
    have hh : (2:ℤ)^r>0 := by positivity
    omega
  rw [Int.ediv_eq_zero_of_lt (by decide : 0≤(1:ℤ)) hp]
  decide

lemma T_bound (k : ℕ) (hk : k>0) (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1)) :
    bound (T k) (max 3 (8*(k-1)+1)) := by
  apply truncDigits_bound
  intro c hc
  by_cases hz : c=0
  · subst c
    rw [A_digit0]
    exact bound_mono A0_bound (by omega)
  · apply bound_mono (h c (by omega) hc)
    have hm : c≤k-1 := by omega
    omega

lemma V_square_list (k : ℕ) (hk : k>0)
    (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1)) :
    ∃ L : List (ℕ×ESeries), V k ^2-1=costList L ∧ ∀ p∈L,wGood p := by
  let Z := fun c => if c<k then dV c else 0
  have h0 : Z 0=V0 := by simp [Z,hk,dV_zero]
  have hV : ∀ c>0, bound (Z c) (8*c) := by
    intro c hc
    by_cases hh : c<k
    · simp only [Z,ite_eq_left hh]
      exact dV_bound c hc (h c hc hh)
    · simp only [Z,ite_eq_right hh]
      exact bound_zero _
  have hZ : ∀ c>0, eCoeff 0 (Z c)=0 := by
    intro c hc
    by_cases hh : c<k
    · simp [Z,hh,dV_const c hc]
    · simp [Z,hh]
  have he : (∑ c ∈ Finset.range k,costTerm (c,Z c))=V k := by
    unfold V truncDigits
    apply Finset.sum_congr rfl
    intro c hc
    simp [costTerm,Z,Finset.mem_range.mp hc,dV]
  obtain ⟨L,hL,hgood⟩ := squareTerms Z h0 hV hZ k hk
  rw [he] at hL
  exact ⟨L,hL,hgood⟩

lemma V_bounds (k : ℕ) (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1)) :
    ∀ e<k, bound (dV e) (if e=0 then 2 else 8*e) := by
  intro e he
  by_cases hz : e=0
  · subst e
    simpa [dV_zero] using V0_bound
  · rw [ite_eq_right hz]
    exact dV_bound e (by omega) (h e (by omega) he)

lemma W_part_tail (k c i m : ℕ) (hk : k>0)
    (hc : i≤(if c=0 then 3 else 8*c+1))
    (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1))
    (L : List (ℕ×ESeries)) (hL : ∀ p∈L,wGood p) :
    tailZero (k+1) (8*k)
      (costTerm (c,eTerm i) * (if i%2=0 then 1 else V k) * ((1+costList L)^m-1)) := by
  split_ifs with hi
  · rw [mul_one]
    have he : costTerm (c,eTerm i)=costTerm (c+0,eTerm i*1) := by simp
    rw [he]
    exact wBinomial_tail L hL k c i 0 m 1 hk hc (bound_mono bound_one (by omega))
  · unfold V truncDigits
    rw [Finset.mul_sum,Finset.sum_mul]
    apply tailZero_sum
    intro e he
    have hh : costTerm (c,eTerm i) * (((2:ℤ)^e:ℤ):ESeries)*digit (eDeriv A) e =
        costTerm (c+e,eTerm i*dV e) := by
      simp only [costTerm,dV,pow_add,Int.cast_mul]
      ring
    rw [← mul_assoc _ _ _,hh]
    exact wBinomial_tail L hL k c i e m (dV e) hk hc (V_bounds k h e (Finset.mem_range.mp he))


def simple (P Q : ESeries) (d : ℕ) : ESeries :=
  ∑ i ∈ Finset.range (d+1), (eCoeff i P:ESeries)*eTerm i*(if i%2=0 then 1 else Q)

lemma sub_pow_split (P : ESeries) (m : ℕ) :
    P^m=(if m%2=0 then 1 else P)*(1+(P^2-1))^(m/2) := by
  rw [add_sub_cancel]
  rw [← pow_mul]
  by_cases h : m%2=0
  · rw [ite_eq_left h,one_mul,show 2*(m/2)=m by omega]
  · rw [ite_eq_right h,← pow_succ',show 2*(m/2)+1=m by omega]

lemma W_residual (k : ℕ) (hk : k>0)
    (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1)) :
    tailZero (k+1) (8*k) (eSub (T k) (V k)-simple (T k) (V k) (max 3 (8*(k-1)+1))) := by
  obtain ⟨L,hL,hgood⟩ := V_square_list k hk h
  rw [eSub_finite _ _ _ (T_bound k hk h),simple,← Finset.sum_sub_distrib]
  apply tailZero_sum
  intro i hi
  have hfac : (V k)^(5*i)=(if i%2=0 then 1 else V k)*(1+costList L)^(5*i/2) := by
    rw [sub_pow_split,show (5*i)%2=i%2 by omega,hL]
  rw [hfac]
  have he : (eCoeff i (T k):ESeries)*eTerm i*((if i%2=0 then 1 else V k)*(1+costList L)^(5*i/2))-
      (eCoeff i (T k):ESeries)*eTerm i*(if i%2=0 then 1 else V k) =
      (eCoeff i (T k):ESeries)*eTerm i*(if i%2=0 then 1 else V k)*((1+costList L)^(5*i/2)-1) := by ring
  rw [he]
  have hd : eCoeff i (T k) = ∑ c ∈ Finset.range k, (2:ℤ)^c*eCoeff i (dA c) := by
    rw [T,truncDigits,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [eCoeff_int_mul]
    rfl
  rw [hd,Int.cast_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply tailZero_sum
  intro c hc
  have hc' := Finset.mem_range.mp hc
  by_cases hci : i≤(if c=0 then 3 else 8*c+1)
  · have ee : (((2:ℤ)^c*(eCoeff i (dA c)) : ℤ):ESeries)*eTerm i*(if i%2=0 then 1 else V k)*
        ((1+costList L)^(5*i/2)-1) =
        ((eCoeff i (dA c):ℤ):ESeries)*(costTerm (c,eTerm i)*(if i%2=0 then 1 else V k)*
          ((1+costList L)^(5*i/2)-1)) := by simp only [costTerm,Int.cast_mul]; ring
    rw [ee]
    exact tailZero_int_mul (W_part_tail k c i (5*i/2) hk hci h L hgood) _
  · have hbound : bound (dA c) (if c=0 then 3 else 8*c+1) := by
      by_cases hz : c=0
      · subst c
        simpa [dA,A_digit0] using A0_bound
      · rw [ite_eq_right hz]
        exact h c (by omega) hc'
    rw [hbound i (by omega),mul_zero,Int.cast_zero,zero_mul,zero_mul,zero_mul]
    exact tailZero_zero _ _

end
end HannaPowers
