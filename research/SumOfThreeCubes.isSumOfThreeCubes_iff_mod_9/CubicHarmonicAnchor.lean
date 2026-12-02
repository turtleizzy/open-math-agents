import DegreeOneRichIntervals
import SquarefreeCubicSlopeLattices

/-! Root primes in a moving interval give a positive proportion of points
whose cubic value has a prime in that interval, on any fixed parameter progression. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicAnchor
open Finset PrimeDenominatorForms SquarefreeCubicParameters DegreeOnePrimeEuler
open scoped Classical

def primes (a b c d : ℤ) (t : ℕ) := ((Nat.primesBelow (t^9+1)).filter (HasRoot a b c d)) \
  ((Nat.primesBelow (t^8+1)).filter (HasRoot a b c d))

theorem mem_primes {a b c d : ℤ} {t p : ℕ} :
    p∈primes a b c d t ↔ p.Prime ∧ HasRoot a b c d p ∧ t^8<p ∧ p≤t^9 := by
  simp only [primes,mem_sdiff,mem_filter,Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨⟨hi,pp⟩,hr⟩,lo⟩
    exact ⟨pp,hr,by by_contra! bad; exact lo ⟨⟨by omega,pp⟩,hr⟩,by omega⟩
  · rintro ⟨pp,hr,lo,hi⟩
    exact ⟨⟨⟨by omega,pp⟩,hr⟩,fun bad => by have := bad.1.1; omega⟩

theorem prime_mass (a b c d : ℤ) (t : ℕ) :
    ∑ p ∈ primes a b c d t, (1:ℝ)/p =
      rootSum a b c d (t^9)-rootSum a b c d (t^8) := by
  have cmp : t^8≤t^9 := by
    by_cases z : t=0
    · simp [z]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  exact sum_sdiff_eq_sub (filter_subset_filter _ (Nat.primesBelow_mono (Nat.succ_le_succ cmp)))

def val (a b c d : ℤ) (M A B Y : ℕ) (z : ℕ × ℕ) : ℤ :=
  form a b c d (SquarefreeCubicGrid.coord M A Y z.1) (SquarefreeCubicGrid.coord M B Y z.2)

def hits (a b c d : ℤ) (M A B Y p : ℕ) :=
  (SquarefreeCubicGrid.grid Y).filter fun z => (p:ℤ)∣val a b c d M A B Y z

def anchored (a b c d : ℤ) (M A B Y t : ℕ) :=
  (primes a b c d t).biUnion fun p => hits a b c d M A B Y p

theorem fiber_bound {a b c d : ℤ} {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (root : (a:ZMod p)*r^3+b*r^2+c*r+d=0) (M A B Y : ℕ) (hu : (M:ZMod p)≠0) :
    (SquarefreeCubicSlopeLattices.fiber r ((r*(B+M*Y)-(A+M*Y))/(M:ZMod p)) 0 0 Y).card ≤
      (hits a b c d M A B Y p).card := by
  let s := ((r*(B+M*Y)-(A+M*Y))/(M:ZMod p))
  have identify := SquarefreeCubicSlopeLattices.affine_fiber r (M:ℤ)
    ((A:ℤ)+M*Y) ((B:ℤ)+M*Y) 0 0 (by simpa using hu) Y
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at identify
  rw [←identify]
  apply card_le_card_of_injOn (fun z : ℤ × ℤ => (z.1.toNat,z.2.toNat))
  · rintro ⟨i,j⟩ h
    obtain ⟨hg,he⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hg
    obtain ⟨i0,il⟩ := mem_Ico.mp hi
    obtain ⟨j0,jl⟩ := mem_Ico.mp hj
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show i.toNat<Y by omega),mem_range.mpr (show j.toNat<Y by omega)⟩,?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simp only [SquarefreeCubicSlopeLattices.residue,Int.cast_add,Int.cast_mul,Int.cast_natCast] at he
    let U := SquarefreeCubicGrid.coord M A Y i.toNat
    let V := SquarefreeCubicGrid.coord M B Y j.toNat
    have eq : (U:ZMod p)=r*V := by
      dsimp [U,V,SquarefreeCubicGrid.coord]
      push_cast
      have ci : (i.toNat:ZMod p)=(i:ZMod p) := by rw [←Int.cast_natCast (R:=ZMod p) i.toNat, Int.toNat_of_nonneg (show (0:ℤ) ≤ i from i0)]
      have cj : (j.toNat:ZMod p)=(j:ZMod p) := by rw [←Int.cast_natCast (R:=ZMod p) j.toNat, Int.toNat_of_nonneg (show (0:ℤ) ≤ j from j0)]
      rw [ci,cj]
      linear_combination he
    change ((form a b c d U V:ℤ):ZMod p)=0
    simp only [form,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,eq]
    linear_combination (V:ZMod p)^3*root
  · rintro ⟨i,j⟩ h ⟨u,v⟩ g same
    obtain ⟨i0,_⟩ := mem_Ico.mp (mem_product.mp (mem_filter.mp h).1).1
    obtain ⟨j0,_⟩ := mem_Ico.mp (mem_product.mp (mem_filter.mp h).1).2
    obtain ⟨u0,_⟩ := mem_Ico.mp (mem_product.mp (mem_filter.mp g).1).1
    obtain ⟨v0,_⟩ := mem_Ico.mp (mem_product.mp (mem_filter.mp g).1).2
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj same
    exact Prod.ext (by omega) (by omega)

theorem point_bound {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {M A B Y : ℕ} (hA : A<M) (hB : B<M) (ypos : 0<Y)
    (z : ℕ×ℕ) (hz : z∈SquarefreeCubicGrid.grid Y) :
    0<(val a b c d M A B Y z).natAbs ∧ (val a b c d M A B Y z).natAbs ≤
      (a.natAbs+b.natAbs+c.natAbs+d.natAbs)*(2*(M*Y))^3 := by
  obtain ⟨u,v⟩ := mem_product.mp (SquarefreeCubicGrid.point_mem_box hA hB hz)
  obtain ⟨_,uMax⟩ := mem_Ico.mp u
  obtain ⟨vlo,vMax⟩ := mem_Ico.mp v
  exact ⟨Int.natAbs_pos.mpr (value_ne_zero ha irr _ _ ((Nat.mul_pos (Nat.zero_lt_of_lt hA) ypos).trans_le vlo)),
    value_natAbs_le _ _ _ _ uMax.le vMax.le⟩

theorem bounded_anchors {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {M A B Y t : ℕ} (hA : A<M) (hB : B<M) (ypos : 0<Y)
    (height : (a.natAbs+b.natAbs+c.natAbs+d.natAbs)*(2*(M*Y))^3 ≤ (t^8)^3)
    (z : ℕ×ℕ) (hz : z∈SquarefreeCubicGrid.grid Y) :
    ((primes a b c d t).filter (fun p : ℕ => (p:ℤ)∣val a b c d M A B Y z)).card ≤ 2 := by
  by_contra! h
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := two_lt_card_iff.mp h
  obtain ⟨memP,pd⟩ := mem_filter.mp hp
  obtain ⟨memQ,qd⟩ := mem_filter.mp hq
  obtain ⟨memR,rd⟩ := mem_filter.mp hr
  obtain ⟨pp,_,lp,_⟩ := mem_primes.mp memP
  obtain ⟨qp,_,lq,_⟩ := mem_primes.mp memQ
  obtain ⟨rp,_,lr,_⟩ := mem_primes.mp memR
  have d := (Nat.coprime_primes pp qp).mpr pq
  have e := ((Nat.coprime_primes pp rp).mpr pr).mul_left ((Nat.coprime_primes qp rp).mpr qr)
  have dvd := e.mul_dvd_of_dvd_of_dvd (d.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp pd)
    (Int.natCast_dvd.mp qd)) (Int.natCast_dvd.mp rd)
  obtain ⟨nz,bound⟩ := point_bound ha irr hA hB ypos z hz
  have strict : (t^8)^3 < p*q*r := by
    rw [pow_succ,pow_two]
    gcongr
  exact (not_lt_of_ge ((Nat.le_of_dvd nz dvd).trans (bound.trans height))) strict

private theorem anchored_sum {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {M A B Y t : ℕ} (hA : A<M) (hB : B<M) (ypos : 0<Y)
    (height : (a.natAbs+b.natAbs+c.natAbs+d.natAbs)*(2*(M*Y))^3 ≤ (t^8)^3) :
    ∑ p ∈ primes a b c d t, (hits a b c d M A B Y p).card ≤ 2*(anchored a b c d M A B Y t).card := by
  let P := primes a b c d t
  let G := SquarefreeCubicGrid.grid Y
  let T := anchored a b c d M A B Y t
  let dv (p : ℕ) (z : ℕ×ℕ) := (p:ℤ)∣val a b c d M A B Y z
  have sub (z) (h : z∈T) : z∈G := by
    obtain ⟨p,_,inHit⟩ := mem_biUnion.mp h
    exact (mem_filter.mp inHit).1
  have identify (p) (hp : p∈P) : hits a b c d M A B Y p=T.filter (dv p) := by
    ext z
    constructor
    · intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,h⟩,(mem_filter.mp h).2⟩
    · intro h
      obtain ⟨inT,dvd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sub _ inT,dvd⟩
  calc
    _ = ∑ p ∈ P, (T.filter (dv p)).card := sum_congr rfl (fun p hp => congrArg card (identify p hp))
    _ = ∑ z ∈ T, (P.filter fun p => dv p z).card := by
      simp only [card_eq_sum_ones,sum_filter]; rw [sum_comm]
    _ ≤ ∑ _z ∈ T, 2 := sum_le_sum fun z hz => bounded_anchors ha irr hA hB ypos height _ (sub _ hz)
    _ = _ := by simp [T,Nat.mul_comm]

theorem abundant (a b c d : ℤ) (ha : a≠0) (irr : Irreducible (polynomial a b c d)) :
    ∃ c₀ : ℝ, 0<c₀ ∧ ∀ M A B N : ℕ, A<M → B<M → 0<N → ∀ L : ℕ,
      ∃ t : ℕ, L<t ∧ c₀*((N*t^7:ℕ):ℝ)^2 ≤ (anchored a b c d M A B (N*t^7) t).card := by
  obtain ⟨c₀,hc,mass⟩ := rich_intervals a b c d irr (m:=8) (n:=9) (by decide) (by decide)
  refine ⟨c₀/8,by positivity,?_⟩
  intro M A B N hA hB hN L
  let C := a.natAbs+b.natAbs+c.natAbs+d.natAbs
  have hM := Nat.zero_lt_of_lt hA
  let K := 2+L+32*(C+1)+M+a.natAbs+(C+1)*(2*(M*N))^3
  obtain ⟨t,ht,hmass⟩ := mass K
  have tp : 0<t := by dsimp [K] at ht; omega
  let Y := N*t^7
  have yp : 0<Y := Nat.mul_pos hN (pow_pos tp _)
  have t1 : 1≤t := tp
  have ht8 : t≤t^8 := by simpa using (Nat.pow_le_pow_right t1 (by decide : 1≤8))
  have ht3 : t≤t^3 := by simpa using (Nat.pow_le_pow_right t1 (by decide : 1≤3))
  have htY : t^7≤Y := Nat.le_mul_of_pos_left _ hN
  have height : C*(2*(M*Y))^3≤(t^8)^3 := by
    have s : C*(2*(M*N))^3≤t^3 := by
      apply le_trans _ ht3
      dsimp [K] at ht; rw [Nat.add_mul] at ht; omega
    calc C*(2*(M*Y))^3 = (C*(2*(M*N))^3)*(t^7)^3 := by dsimp [Y]; ring
         _ ≤ t^3*(t^7)^3 := Nat.mul_le_mul_right _ s
         _ = _ := by ring
  have per (p : ℕ) (h : p∈primes a b c d t) :
      ((Y:ℝ)^2/4)*((1:ℝ)/p) ≤ (hits a b c d M A B Y p).card := by
    obtain ⟨pp,hroot,lp,up⟩ := mem_primes.mp h
    let : Fact p.Prime := ⟨pp⟩
    have unit : (M:ZMod p)≠0 := fun z =>
      (Nat.not_lt_of_ge (Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff ..).mp z)))
        (by dsimp [K] at ht; omega)
    have lead : (a:ZMod p)≠0 := fun z =>
      (Nat.not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha)
        (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z))))
        (by dsimp [K] at ht; omega)
    obtain ⟨r,root⟩ := hroot.resolve_left lead
    obtain ⟨R,Rbound,fit⟩ := SquarefreeCubicSlopeLattices.slope_count ha irr r root
    have rle : R≤(8*(C+1))*t^6 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
      calc
        _ ≤ 8*C*p^2 := Rbound
        _ ≤ 8*C*(t^9)^2 := by gcongr
        _ = (8*C)*(t^6)^3 := by ring
        _ ≤ (8*(C+1))^3*(t^6)^3 := by
          apply Nat.mul_le_mul_right
          exact (Nat.mul_le_mul_left 8 (Nat.le_succ C)).trans
            (by simpa using Nat.pow_le_pow_right (show 1≤8*(C+1) by omega) (by decide : 1≤3))
        _ = _ := by ring
    have radius : 4*R≤Y := by
      apply le_trans _ htY
      have h32 : 4*(8*(C+1))≤t := by dsimp [K] at ht; omega
      calc 4*R ≤ 4*((8*(C+1))*t^6) := Nat.mul_le_mul_left _ rle
           _ = (4*(8*(C+1)))*t^6 := by ring
           _ ≤ t*t^6 := Nat.mul_le_mul_right _ h32
           _ = _ := by ring
    have small := (fit ((r*(B+M*Y)-(A+M*Y))/(M:ZMod p)) 0 0 Y).1
    have count := small.trans (Nat.mul_le_mul_left p (fiber_bound r root M A B Y unit))
    have pred : Y≤2*(Y-2*R) := by omega
    have mult := (Nat.pow_le_pow_left pred 2).trans (show (2*(Y-2*R))^2 ≤
        4*(p*(hits a b c d M A B Y p).card) by rw [mul_pow]; exact Nat.mul_le_mul_left 4 count)
    have lifted : (Y:ℝ)^2 ≤ 4*((p:ℝ)*(hits a b c d M A B Y p).card) := by exact_mod_cast mult
    have ppR : (0:ℝ)<p := by exact_mod_cast pp.pos
    rw [one_div,mul_inv_le_iff₀ ppR]; linarith
  rw [←prime_mass] at hmass
  have sumPer := sum_le_sum per
  rw [←mul_sum] at sumPer
  have both := (mul_le_mul_of_nonneg_left hmass (show (0:ℝ)≤(Y:ℝ)^2/4 by positivity)).trans sumPer
  have up : (∑ p ∈ primes a b c d t, ((hits a b c d M A B Y p).card:ℝ)) ≤
      2*(anchored a b c d M A B Y t).card := by exact_mod_cast anchored_sum ha irr hA hB yp height
  exact ⟨t,by dsimp [K] at ht; omega,by change c₀/8*(Y:ℝ)^2≤_; linarith [both.trans up]⟩

#print axioms abundant
#print axioms fiber_bound
#print axioms bounded_anchors
end ThreeCubesResearch.CubicHarmonicAnchor
