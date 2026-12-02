import CubicPath
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Removing fixed prime divisors from the common denominator polynomial
of a family whose two affine endpoints have coprime denominators. -/

namespace ThreeCubesResearch.PolynomialDenominators

open CubicPath Polynomial

private theorem eval_congr {k s t : ℤ} (h : s ≡ t [ZMOD k]) (f : ℤ[X]) :
    f.eval s ≡ f.eval t [ZMOD k] := Int.modEq_of_dvd (h.dvd.trans (sub_dvd_eval_sub t s f))

private theorem cast_modEq {k s t : ℕ} (h : s ≡ t [MOD k]) :
    (s:ℤ) ≡ (t:ℤ) [ZMOD (k:ℤ)] := by exact_mod_cast h

/-- Choose one common scale at a specialization. All its prime factors divide
M, and after division the denominator avoids every prime dividing M. -/
theorem simultaneous (F : Point ℤ[X]) (M : ℕ) (hM : M≠0)
    (local_data : ∀ p ∈ M.primeFactors, ∃ (r : ℕ) (c : ℤ) (q : Point ℤ),
      c≠0 ∧ atParam F r=scale c q ∧ ¬(p:ℤ) ∣ q 3) :
    ∃ (t g : ℕ) (Q : Point ℤ), g≠0 ∧ atParam F t=scale (g:ℤ) Q ∧
      IsCoprime (M:ℤ) (Q 3) ∧ (∀ p : ℕ, p.Prime → p ∣ g → p ∣ M) := by
  classical
  let S := {p // p ∈ M.primeFactors}
  have fact (i : S) := Nat.prime_of_mem_primeFactors i.property
  choose r c q hc hF hq using fun (i : S) => local_data i.val i.property
  let e (i : S) := padicValNat i.val (c i).natAbs
  let s (i : S) := i.val^(e i+1)
  have pair : Set.Pairwise (Finset.univ : Finset S) (fun i j => (s i).Coprime (s j)) := by
    intro i _ j _ h
    exact (((Nat.coprime_primes (fact i) (fact j)).2 (fun he => h (Subtype.ext he))).pow_left _).pow_right _
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset r s Finset.univ
    (fun i _ => pow_ne_zero _ (fact i).ne_zero) pair
  have ev (i : S) (j : Fin 4) :
      (F j).eval (t:ℤ) ≡ c i*q i j [ZMOD ((i.val:ℤ)^(e i+1))] := by
    have h := cast_modEq (ht i (Finset.mem_univ i))
    change (t:ℤ) ≡ (r i:ℤ) [ZMOD ((s i:ℕ):ℤ)] at h
    simp only [s,Nat.cast_pow] at h
    have he : (F j).eval (r i:ℤ)=c i*q i j := congrFun (hF i) j
    rw [← he]; exact eval_congr h (F j)
  have hdiv_c (i : S) : (i.val:ℤ)^(e i) ∣ c i := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa [e] using (pow_padicValNat_dvd (p:=i.val) (n:=(c i).natAbs))
  have hndiv_c (i : S) : ¬(i.val:ℤ)^(e i+1) ∣ c i := by
    let : Fact i.val.Prime := ⟨fact i⟩
    intro h
    apply pow_succ_padicValNat_not_dvd (p:=i.val) (n:=(c i).natAbs) (by simpa using hc i)
    simpa [e] using Int.natAbs_dvd_natAbs.mpr h
  let g := Finset.univ.lcm (fun i : S => i.val^(e i))
  have hg : g≠0 := Finset.lcm_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (fact i).ne_zero)
  have hd (j : Fin 4) : (g:ℤ) ∣ (F j).eval (t:ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    apply Finset.lcm_dvd_iff.2
    intro i _
    have h := (ev i j).of_dvd (pow_dvd_pow (i.val:ℤ) (Nat.le_succ _))
    have he := h.dvd_iff.mpr (dvd_mul_of_dvd_left (hdiv_c i) _)
    simpa using Int.natAbs_dvd_natAbs.mpr he
  choose Q hQ using hd
  have hgood (i : S) : ¬(i.val:ℤ) ∣ Q 3 := by
    intro hbad
    have hg' : (i.val:ℤ)^e i ∣ (g:ℤ) := by
      exact_mod_cast (Finset.dvd_lcm (s:=Finset.univ) (f:=fun j : S => j.val^e j) (Finset.mem_univ i))
    have hbad' : (i.val:ℤ)^(e i+1) ∣ (F 3).eval (t:ℤ) := by
      rw [hQ 3,pow_succ]; exact mul_dvd_mul hg' hbad
    have pp : Prime (i.val:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using fact i)
    exact hndiv_c i ((pp.coprime_iff_not_dvd.2 (hq i)).pow_left.dvd_of_dvd_mul_right
      ((ev i 3).dvd_iff.mp hbad'))
  refine ⟨t,g,Q,hg,funext hQ,?_,?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
    apply Nat.coprime_of_dvd
    intro p hp hpM hpQ
    exact hgood ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpM,hM⟩⟩
      (Int.natAbs_dvd_natAbs.mp (by simpa using hpQ))
  · intro p hp hpg
    have hgprod : g ∣ ∏ i : S, i.val^(e i) := Finset.lcm_dvd_iff.2
      (fun i _ => Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp (hpg.trans hgprod)
    have e' := (Nat.prime_dvd_prime_iff_eq hp (fact i)).1 (hp.dvd_of_dvd_pow hi)
    exact e' ▸ Nat.dvd_of_mem_primeFactors i.property

/-- The normalized specialization may also avoid the zeros of a given
nonzero polynomial. Moving the parameter by a multiple of gM preserves
the common scale and every denominator congruence used above. -/
theorem simultaneous_avoid (F : Point ℤ[X]) (M : ℕ) (hM : M≠0) (E : ℤ[X]) (hE : E≠0)
    (local_data : ∀ p ∈ M.primeFactors, ∃ (r : ℕ) (c : ℤ) (q : Point ℤ),
      c≠0 ∧ atParam F r=scale c q ∧ ¬(p:ℤ) ∣ q 3) :
    ∃ (T g : ℕ) (W : Point ℤ), g≠0 ∧ atParam F T=scale (g:ℤ) W ∧
      IsCoprime (M:ℤ) (W 3) ∧ E.eval (T:ℤ) ≠ 0 := by
  classical
  obtain ⟨t,g,Q,hg,hQ,hcop,_⟩ := simultaneous F M hM local_data
  let param (z : ℕ) : ℕ := t+g*M*z
  have inj : Function.Injective (fun z : ℕ => (param z : ℤ)) := by
    intro x y h
    change (param x : ℤ)=(param y : ℤ) at h
    have e : t+g*M*x=t+g*M*y := Nat.cast_injective (R:=ℤ) h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero hg hM)) (Nat.add_left_cancel e)
  obtain ⟨z,hz⟩ := (E.roots.toFinset.finite_toSet.preimage inj.injOn).exists_notMem
  have nz : E.eval (param z:ℤ)≠0 := fun e => hz (Multiset.mem_toFinset.2 ((mem_roots hE).2 e))
  have div (i : Fin 4) : (g:ℤ)*(M:ℤ) ∣ (F i).eval (param z:ℤ)-(F i).eval (t:ℤ) := by
    apply Dvd.dvd.trans _ (sub_dvd_eval_sub _ _ (F i))
    exact ⟨(z:ℤ),by simp [param]⟩
  choose w hw using div
  let W : Point ℤ := fun i => Q i+(M:ℤ)*w i
  refine ⟨param z,g,W,hg,?_,?_,nz⟩
  · funext i
    have e : (F i).eval (t:ℤ)=(g:ℤ)*Q i := congrFun hQ i
    change (F i).eval (param z:ℤ)=(g:ℤ)*(Q i+(M:ℤ)*w i)
    linear_combination hw i + e
  · obtain ⟨u,v,huv⟩ := hcop
    exact ⟨u-v*w 3,v,by dsimp [W]; linear_combination huv⟩

/-- The same four integer polynomials work for all primes. No prime divides
every value of the fourth polynomial. -/
def AdmissibleFamily (n : ℤ) : Prop :=
  ∃ F : Point ℤ[X], (∀ t, On n (atParam F t)) ∧
    ∀ p : ℕ, p.Prime → ∃ t : ℤ, ¬(p:ℤ) ∣ (F 3).eval t

private theorem no_common {a b : ℤ} (h : IsCoprime a b) {p : ℕ} (hp : p.Prime)
    (ha : (p:ℤ) ∣ a) : ¬(p:ℤ) ∣ b := by
  intro hb
  obtain ⟨x,y,he⟩ := h
  have hd : (p:ℤ) ∣ 1 := he ▸ dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast hd))

theorem of_endpoints {n a b : ℤ} (F : Point ℤ[X]) (P Q : Point ℤ)
    (hF : ∀ t, On n (atParam F t)) (h0 : atParam F 0=scale a P)
    (h1 : atParam F 1=scale b Q) (ha : a≠0) (hb : b≠0)
    (hP : P 3≠0) (hQ : Q 3≠0) (hcop : IsCoprime (P 3) (Q 3)) :
    AdmissibleFamily n := by
  classical
  let D0 := a*P 3
  let D1 := b*Q 3
  let M := (D0*D1).natAbs
  have hM : M≠0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hP) (mul_ne_zero hb hQ))
  obtain ⟨t,g,W,hg,hW,hMW,hsupport⟩ := simultaneous F M hM (by
    intro p hpM
    have hp := Nat.prime_of_mem_primeFactors hpM
    by_cases hd : (p:ℤ) ∣ P 3
    · exact ⟨1,b,Q,hb,by simpa using h1,no_common hcop hp hd⟩
    · exact ⟨0,a,P,ha,by simpa using h0,hd⟩)
  choose H hH using fun i => X_sub_C_dvd_sub_C_eval (a:=(t:ℤ)) (p:=F i)
  let T : ℤ[X] := C (t:ℤ)+C ((g:ℤ)*(M:ℤ))*X
  let Z : Point ℤ[X] := fun i => C (W i)+C (M:ℤ)*X*(H i).comp T
  have ht (z : ℤ) (i : Fin 4) :
      (F i).eval ((t:ℤ)+(g:ℤ)*(M:ℤ)*z)=(g:ℤ)*(Z i).eval z := by
    have he := congrArg (eval ((t:ℤ)+(g:ℤ)*(M:ℤ)*z)) (hH i)
    simp only [eval_sub,eval_C,eval_mul,eval_X] at he
    have hw : (F i).eval (t:ℤ) = (g:ℤ)*W i := congrFun hW i
    rw [hw] at he
    simp [Z,T,eval_comp]
    linear_combination he
  refine ⟨Z,?_,?_⟩
  · intro z
    have h := hF ((t:ℤ)+(g:ℤ)*(M:ℤ)*z)
    simp only [On,atParam,ht] at h ⊢
    apply mul_left_cancel₀ (pow_ne_zero 3 (show (g:ℤ)≠0 by exact_mod_cast hg))
    linear_combination h
  · intro p hp
    by_cases hpM : p ∣ M
    · refine ⟨0,?_⟩
      simpa [Z] using no_common hMW hp (by exact_mod_cast hpM)
    have hpg : ¬p ∣ g := fun hd => hpM (hsupport p hp hd)
    have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    have hgm : ¬(p:ℤ) ∣ (g:ℤ)*(M:ℤ) := by exact_mod_cast fun h => (hp.dvd_mul.mp h).elim hpg hpM
    obtain ⟨u,v,huv⟩ := pp.coprime_iff_not_dvd.2 hgm
    let z := -(t:ℤ)*v
    refine ⟨z,?_⟩
    intro hbad
    have hz : (t:ℤ)+(g:ℤ)*(M:ℤ)*z ≡ 0 [ZMOD (p:ℤ)] := by
      apply Int.modEq_zero_iff_dvd.2
      refine ⟨(t:ℤ)*u,?_⟩
      dsimp [z]; linear_combination -(t:ℤ)*huv
    have hbad0 := (eval_congr hz (F 3)).dvd_iff.mp ((ht z 3) ▸ dvd_mul_of_dvd_right hbad _)
    have he0 : (F 3).eval 0 = D0 := congrFun h0 3
    rw [he0] at hbad0
    exact hpM (by simpa [M] using Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_left hbad0 D1))

end ThreeCubesResearch.PolynomialDenominators
