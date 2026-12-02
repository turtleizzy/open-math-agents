import CubicHarmonicSelection

/-! A fixed irreducible binary cubic has primitive squarefree values avoiding
every prime in a set whose reciprocal sum converges, and avoiding any finite
initial interval of primes. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicAvoidance
open Finset PrimeDenominatorForms SquarefreeCubicGrid CubicHarmonicAnchor CubicHarmonicExclusions
  CubicHarmonicSelection
open scoped Classical

def reciprocal (E : ℕ→Prop) (p : ℕ) : ℝ := if p.Prime ∧ E p then (1:ℝ)/p else 0

theorem uniform_tail {E : ℕ→Prop} (sum : Summable (reciprocal E)) {ε : ℝ} (ep : 0<ε) :
    ∃ k : ℕ, ∀ K W : ℕ, k≤K → tail E K W < ε := by
  obtain ⟨s,after⟩ := summable_iff_vanishing_norm.mp sum ε ep
  refine ⟨s.sup id,?_⟩
  intro K W big
  have dis : Disjoint (primesIn E K W) s := by
    apply disjoint_left.mpr
    intro p hp hps
    have low := (mem_primesIn.mp hp).1
    exact (not_lt_of_ge ((le_sup (f:=id) hps).trans big)) low
  have lt := after _ dis
  have eq : (∑p ∈ primesIn E K W, reciprocal E p)=tail E K W := by
    apply sum_congr rfl
    intro p hp
    simp [reciprocal,(mem_primesIn.mp hp).2.2.1,(mem_primesIn.mp hp).2.2.2]
  have pos : 0≤tail E K W := by dsimp [tail]; positivity
  simpa [eq,Real.norm_eq_abs,abs_of_nonneg pos] using lt

theorem height_bounds (C M N t : ℕ) (mp : 0<M) (np : 0<N) (tp : 0<t)
    (lt : 8*C*(M*N)≤t) :
    let Y := N*t^7
    let H := 1+2*(M*N)+C*(2*(M*N))^3
    2*(M*Y)≤H*t^11 ∧ C*(2*(M*Y))^3≤(H*t^11)^2 ∧
      C*(2*(M*Y))^3≤(M*Y)^2*t^8 ∧ t^9≤(M*Y)^2 := by
  intro Y H
  have Hpos : 0<H := by dsimp [H]; omega
  have t1 : 1≤t := tp
  have low : 2*(M*N)≤H := by dsimp [H]; omega
  have hi : C*(2*(M*N))^3≤H := by dsimp [H]; omega
  have H2 : H≤H^2 := by simpa using Nat.pow_le_pow_right Hpos (by decide : 1≤2)
  have mn1 : 1≤M*N := Nat.mul_pos mp np
  constructor
  · calc 2*(M*Y) = (2*(M*N))*t^7 := by dsimp [Y]; ring
         _ ≤ H*t^11 := Nat.mul_le_mul low (Nat.pow_le_pow_right t1 (by decide))
  constructor
  · calc C*(2*(M*Y))^3 = (C*(2*(M*N))^3)*t^21 := by dsimp [Y]; ring
         _ ≤ H^2*t^22 := Nat.mul_le_mul (hi.trans H2) (Nat.pow_le_pow_right t1 (by decide))
         _ = _ := by ring
  constructor
  · calc C*(2*(M*Y))^3 = (M*Y)^2*(8*C*(M*N)*t^7) := by dsimp [Y]; ring
         _ ≤ (M*Y)^2*(t*t^7) := by gcongr
         _ = _ := by ring
  · calc t^9 ≤ t^14 := Nat.pow_le_pow_right t1 (by decide)
         _ = (t^7)^2 := by ring
         _ ≤ (M*Y)^2 := Nat.pow_le_pow_left (by dsimp [Y]; rw [←Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ mn1) _

private theorem floor_share (f h u v : ℕ) (ε : ℝ) (hp : 0<h)
    (ub : (f:ℝ) ≤ ε*h) (size : (u:ℝ) ≤ (v:ℝ)) :
    ((f*(u/h):ℕ):ℝ) ≤ ε*v := by
  have hp' : (0:ℝ)<h := by exact_mod_cast hp
  have ep := (nonneg_of_mul_nonneg_left ((Nat.cast_nonneg f).trans ub) hp')
  calc ((f*(u/h):ℕ):ℝ) ≤ (f:ℝ)*((u:ℝ)/h) := by rw [Nat.cast_mul]; gcongr; exact Nat.cast_div_le
       _ = ((f:ℝ)/h)*u := by ring
       _ ≤ ε*v := mul_le_mul ((div_le_iff₀ hp').mpr ub) size (by positivity) ep

set_option maxHeartbeats 800000 in
theorem avoid (E : ℕ→Prop) (sum : Summable (reciprocal E)) (a b c d : ℤ)
    (ha : a≠0) (hc : IsCoprime a d) (irr : Irreducible (polynomial a b c d)) (L : ℕ) :
    ∃u v : ℕ, u.Coprime v ∧ form a b c d u v≠0 ∧ Squarefree (form a b c d u v).natAbs ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣form a b c d u v → L<p ∧ ¬E p := by
  obtain ⟨δ,hδ,anch⟩ := abundant a b c d ha irr
  obtain ⟨k₀,tail₀⟩ := uniform_tail sum (show 0<δ/24 by positivity)
  obtain ⟨k₁,roots⟩ := SquarefreeBonferroni.beyond_slopes a b c d ha irr
  obtain ⟨k₂,bigK⟩ := exists_nat_gt ((32:ℝ)/δ)
  let K := 1+k₀+k₁+k₂+L+a.natAbs
  let M := K.factorial
  have kp : 0<K := by dsimp [K]; omega
  have mp : 0<M := Nat.factorial_pos _
  obtain ⟨A,B,hA,hB,ends⟩ := SquarefreeCubicParameters.endpoint_grid a b c d hc K
  obtain ⟨w₀,tail₁⟩ := uniform_tail sum (show 0<δ/(216*(M:ℝ)^2) by positivity)
  obtain ⟨w₁,bigW⟩ := exists_nat_gt (256*(M:ℝ)^2/δ)
  let W := 1+K+w₀+w₁
  have wp : 0<W := by dsimp [W]; omega
  have kw : K≤W := by dsimp [W]; omega
  let N := W.factorial^2
  have np : 0<N := pow_pos (Nat.factorial_pos _) _
  let C := a.natAbs+b.natAbs+c.natAbs+d.natAbs
  let H := 1+2*(M*N)+C*(2*(M*N))^3
  obtain ⟨t₀,bigT⟩ := exists_nat_gt (24*(H:ℝ)/δ)
  obtain ⟨t,lt,hit⟩ := anch M A B N hA hB np (1+t₀+8*C*(M*N))
  have tp : 0<t := by omega
  let Y := N*t^7
  let P := H*t^11
  have yp : 0<Y := Nat.mul_pos np (pow_pos tp _)
  have lead (p : ℕ) (_ : p.Prime) (pk : K<p) : ¬(p:ℤ)∣a := fun h =>
    (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp h)))
      (by dsimp [K] at pk; omega)
  have unit (p : ℕ) (pp : p.Prime) (pk : K<p) : ¬p∣M := fun h =>
    (not_le_of_gt pk) (pp.dvd_factorial.mp h)
  have divide (p : ℕ) (pp : p.Prime) (pw : p≤W) : p^2∣Y :=
    ((pow_dvd_pow_of_dvd (pp.dvd_factorial.mpr pw) 2)).trans (dvd_mul_right N _)
  have classes (p : ℕ) (pp : p.Prime) (pk : K<p) := roots p pp (by dsimp [K] at pk; omega)
  have low := low_squares (Y:=Y) (A:=A) (B:=B) kp classes divide unit
  have high := high_squares (P:=P) wp hA hB yp (fun p pp pw => classes p pp (kw.trans_lt pw))
  have small := small_union E a b c d (M:=M) (A:=A) (B:=B) (Y:=Y) (K:=K) (W:=W)
    (fun p h => lead p (mem_primesIn.mp h).2.2.1 (mem_primesIn.mp h).1)
    (fun p h => unit p (mem_primesIn.mp h).2.2.1 (mem_primesIn.mp h).1)
    (fun p h => (dvd_pow_self p (by decide : 2≠0)).trans
      (divide p (mem_primesIn.mp h).2.2.1 (mem_primesIn.mp h).2.1))
  have large := large_union E a b c d (K:=W) (W:=(M*Y)^2)
    (fun p h => lead p (mem_primesIn.mp h).2.2.1 (kw.trans_lt (mem_primesIn.mp h).1)) hA hB yp le_rfl
  obtain ⟨ht,hSq,hHit,hAnc⟩ := height_bounds C M N t mp np tp (by omega)
  have rK : (k₂:ℝ)≤K := by exact_mod_cast (show k₂≤K by dsimp [K]; omega)
  have rW : (w₁:ℝ)≤W := by exact_mod_cast (show w₁≤W by dsimp [W]; omega)
  have rT : (t₀:ℝ)≤t := by exact_mod_cast (show t₀≤t by omega)
  have fK : (4:ℝ)≤δ/8*K := by linarith [(div_lt_iff₀ hδ).mp (bigK.trans_le rK)]
  have fW : 32*(M:ℝ)^2≤δ/8*W := by linarith [(div_lt_iff₀ hδ).mp (bigW.trans_le rW)]
  have fT : 3*(H:ℝ)≤δ/8*t := by linarith [(div_lt_iff₀ hδ).mp (bigT.trans_le rT)]
  have tpow : t^12≤Y^2 := by
    calc t^12 ≤ t^14 := Nat.pow_le_pow_right tp (by decide)
         _ = (t^7)^2 := by ring
         _ ≤ Y^2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ np) _
  have rpow : (t:ℝ)^12≤(Y:ℝ)^2 := by exact_mod_cast tpow
  have tlow := floor_share 4 K (Y^2) (Y^2) (δ/8) kp (by simpa using fK) le_rfl
  have highFloor : (((4*(8*(M*Y)^2/W)):ℕ):ℝ) ≤ δ/8*(Y:ℝ)^2 := by
    calc _ ≤ 4*((8*(M*Y)^2:ℕ):ℝ)/W := by
            rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ) (m:=8*(M*Y)^2) (n:=W)) (by norm_num)
         _ ≤ _ := by
            apply (div_le_iff₀ (by exact_mod_cast wp : (0:ℝ)<W)).mpr
            push_cast
            linarith only [mul_le_mul_of_nonneg_right fW (sq_nonneg (Y:ℝ))]
  have pBound : (3:ℝ)*P≤δ/8*(Y:ℝ)^2 := by
    calc (3:ℝ)*P = (3*(H:ℝ))*(t:ℝ)^11 := by dsimp [P]; push_cast; ring
         _ ≤ (δ/8*t)*(t:ℝ)^11 := mul_le_mul_of_nonneg_right fT (by positivity)
         _ = δ/8*(t:ℝ)^12 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left rpow (by positivity)
  have sBound : 3*(Y:ℝ)^2*tail E K W ≤δ/8*(Y:ℝ)^2 := by
    have t₁ := tail₀ K W (by dsimp [K]; omega)
    linarith only [mul_le_mul_of_nonneg_right t₁.le (sq_nonneg (Y:ℝ))]
  have lBound : 27*((M*Y:ℕ):ℝ)^2*tail E W ((M*Y)^2) ≤δ/8*(Y:ℝ)^2 := by
    have t₁ := tail₁ W ((M*Y)^2) (by dsimp [W]; omega)
    have scaled := (lt_div_iff₀ (by positivity : 0<216*(M:ℝ)^2)).mp t₁
    push_cast
    linarith only [mul_le_mul_of_nonneg_right scaled.le (sq_nonneg (Y:ℝ))]
  have lowR := Nat.cast_le (α:=ℝ).mpr low
  have highR := Nat.cast_le (α:=ℝ).mpr high
  push_cast only [Nat.cast_add,Nat.cast_ofNat] at highR
  rw [Nat.cast_pow] at tlow
  have highBound : ((squares a b c d M A B Y W P).card:ℝ) ≤
      δ/8*(Y:ℝ)^2+δ/8*(Y:ℝ)^2 := by
    have h₁ : ((3*P:ℕ):ℝ) ≤ δ/8*(Y:ℝ)^2 := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using pBound
    exact highR.trans (add_le_add h₁ highFloor)
  let G₁ := (squares a b c d M A B Y K W).card
  let G₂ := (squares a b c d M A B Y W P).card
  let G₃ := ((primesIn E K W).biUnion (primitiveHit a b c d M A B Y)).card
  let G₄ := ((primesIn E W ((M*Y)^2)).biUnion (primitiveHit a b c d M A B Y)).card
  let AN := (anchored a b c d M A B Y t).card
  have b₁ : (G₁:ℝ) ≤ δ/8*(Y:ℝ)^2 := lowR.trans tlow
  have b₂ : (G₂:ℝ) ≤ δ/8*(Y:ℝ)^2+δ/8*(Y:ℝ)^2 := highBound
  have b₃ : (G₃:ℝ) ≤ δ/8*(Y:ℝ)^2 := small.trans sBound
  have b₄ : (G₄:ℝ) ≤ δ/8*(Y:ℝ)^2 := large.trans lBound
  have main : δ*(Y:ℝ)^2 ≤ (AN:ℝ) := hit
  have positive : 0<δ*(Y:ℝ)^2 := by positivity
  obtain ⟨u,v,cp,nz,sq,good⟩ := select_at_scale E ha irr hA hB yp kw
    (fun p pp pk i j => ends p pp pk Y i j) ht hSq hHit hAnc (by
      change G₁+G₂+G₃+G₄<AN
      apply (Nat.cast_lt (α:=ℝ)).mp
      push_cast only [Nat.cast_add]
      linarith only [b₁,b₂,b₃,b₄,positive,main])
  exact ⟨u,v,cp,nz,sq,fun p pp div =>
    ⟨(show L≤K by dsimp [K]; omega).trans_lt (good p pp div).1,(good p pp div).2⟩⟩

#print axioms uniform_tail
#print axioms avoid
end ThreeCubesResearch.CubicHarmonicAvoidance
