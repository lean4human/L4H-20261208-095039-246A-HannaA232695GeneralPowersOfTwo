import Target
import Correction

open PowerSeries HannaPowers

lemma HannaPowers.lift_digit (k : ℕ) (hk : k>0)
    (h : ∀ c, 0<c → c<k → bound (dA c) (8*c+1)) :
    bound (dA k) (8*k+1) := by
  let c : ℤ := 2^k
  have hc : c>0 := by dsimp [c]; positivity
  have hc2 : 2∣c := by
    change (2:ℤ)^1 ∣ 2^k
    exact pow_dvd_pow _ (by omega)
  obtain ⟨H,hH⟩ := truncDigits_congruent A k
  have he : A = T k+(c:ESeries)*H := by
    change A-T k=(c:ESeries)*H at hH
    linear_combination hH
  have heV : eDeriv A=V k+(c:ESeries)*eDeriv H := by
    rw [he,eDeriv_add,eDeriv_int_mul,show T k=truncDigits A k from rfl,deriv_truncDigits]
    rfl
  have hlin := linearization (T k) H (V k) (eDeriv H) c hc2
  rw [← he,← heV,← A_equation] at hlin
  have hrec (n : ℕ) (hn : n>8*k) : (2:ℤ) ∣ eCoeff (n+1) H-(1+(n:ℤ))*eCoeff n H := by
    have hl := (congruent_coeff _ _ _).mp hlin n
    rw [heV,map_add,map_add,map_add,eCoeff_int_mul,eCoeff_int_mul,eCoeff_eMk,eDeriv_coeff] at hl
    change c*2 ∣ eCoeff n (V k)+c*eCoeff (n+1) H -
      (eCoeff n (eSub (T k) (V k))+c*eCoeff n (eSub H (V k))+c*correction (T k) (V k) (eDeriv H) n) at hl
    have hR := residual_tail k hk h n hn
    rw [map_sub] at hR
    change (2:ℤ)^k*2 ∣ _ at hR
    change c*2 ∣ _ at hR
    have hp := dvd_add hl hR
    have hp' : c*2 ∣ c*(eCoeff (n+1) H-eCoeff n (eSub H (V k))-correction (T k) (V k) (eDeriv H) n) := by
      convert hp using 1; ring
    have hcanc := (Int.mul_dvd_mul_iff_left (ne_of_gt hc)).mp hp'
    have hh := (congruent_coeff _ _ _).mp (eSub_congr (congruent_refl 2 H) (V_mod2 k hk)) n
    have hs := paritySub_simplify H n
    have hj := correction_simplify k hk H n (by omega)
    have hpairs := dvd_add (dvd_add (dvd_add hcanc hh) hs) hj
    have hcancel : eCoeff (n+1) H-eCoeff n (eSub H (V k))-correction (T k) (V k) (eDeriv H) n +
       (eCoeff n (eSub H (V k))-eCoeff n (eSub H V0)) +
       (eCoeff n (eSub H V0)-(eCoeff n H+if n%4=3 then eCoeff (n-2) H else 0)) +
       (correction (T k) (V k) (eDeriv H) n-
          ((n:ℤ)*eCoeff n H+if n%4=3 then eCoeff (n-2) H else 0)) =
       eCoeff (n+1) H-(1+(n:ℤ))*eCoeff n H-
       2*(if n%4=3 then eCoeff (n-2) H else 0) := by ring
    rw [hcancel] at hpairs
    have hd := dvd_add hpairs (dvd_mul_right (2:ℤ) (if n%4=3 then eCoeff (n-2) H else 0))
    simpa only [sub_add_cancel] using hd
  have hhigh (n : ℕ) (hn : n>8*k+1) : (2:ℤ) ∣ eCoeff n H := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
      have hh := hrec j (by omega)
      have hm : (2:ℤ) ∣ (1+(j:ℤ))*eCoeff j H := by
        by_cases heq : j=8*k+1
        · exact dvd_mul_of_dvd_left (by omega) _
        · exact dvd_mul_of_dvd_right (ih j (by omega) (by omega)) _
      simpa using dvd_add hh hm
  intro n hn
  rw [dA,digit_coeff,he,map_add,eCoeff_int_mul]
  have hzero := T_bound k hk h n (by omega)
  rw [hzero,zero_add]
  change (c*eCoeff n H/c)%2=0
  rw [Int.mul_ediv_cancel_left _ (ne_of_gt hc),Int.emod_eq_zero_of_dvd (hhigh n hn)]

lemma HannaPowers.digit_bound_all (k : ℕ) (hk : k>0) : bound (dA k) (8*k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    exact lift_digit k hk (fun c hc hck => ih c hck hc)

lemma HannaPowers.divisibility (k n : ℕ) (hk : 1<k) (hn : 8*k-6≤n) :
    (2:ℤ)^k ∣ eCoeff n A := by
  have hb : bound (T k) (max 3 (8*(k-1)+1)) :=
    T_bound k (by omega) (fun c hc _ => digit_bound_all c hc)
  have hz := hb n (by omega)
  change eCoeff n (truncDigits A k)=0 at hz
  rw [truncDigits_coeff] at hz
  exact Int.dvd_of_emod_eq_zero hz

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨A.val,exists_integral,fun B hB => solution_unique B A.val hB exists_integral,
    fun n => eCoeff n A,fun n => (eCoeff_spec n A).symm,divisibility⟩
