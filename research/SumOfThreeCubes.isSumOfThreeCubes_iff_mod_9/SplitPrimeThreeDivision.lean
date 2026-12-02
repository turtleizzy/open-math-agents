import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Three-division on the plane cubic with a fixed third coordinate. The
formulas arise by intersecting with the tangent and then joining the original
point to its double. A prime in a third's denominator survives tripling and
gives the rational point at infinity in the reduction of that triple. -/

namespace ThreeCubesResearch.SplitPrimeThreeDivision
open SumOfThreeCubes

def first (a b : ℤ) := -a^9+3*a^6*b^3+6*a^3*b^6+b^9
def second (a b : ℤ) := a^9+6*a^6*b^3+3*a^3*b^6-b^9
def denominator (a b c : ℤ) := 3*a*b*c*(a^6+a^3*b^3+b^6)

def Primitive (a b c : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → (q:ℤ)∣a → (q:ℤ)∣b → (q:ℤ)∣c → False

/-- Clearing the common `a+b` from the chord through the point and its
double yields the tripling polynomials, up to negation (swapping x and y). -/
theorem chord_identity (a b c n : ℤ) (hc : a^3+b^3=n*c^3) :
    let A := -b*(2*a^3+b^3)
    let B := a*(a^3+2*b^3)
    let C := c*(a^3-b^3)
    let f := a^2*A+b^2*B-n*c^2*C
    let g := A^2*a+B^2*b-n*C^2*c
    g*a-f*A=(a+b)*first a b ∧ g*b-f*B=(a+b)*second a b ∧
      g*c-f*C=(a+b)*denominator a b c := by
  dsimp; unfold first second denominator
  constructor
  · linear_combination (a*(a^3-b^3)^2+b*(2*a^3+b^3)*(a^3-b^3))*hc
  constructor
  · linear_combination (b*(a^3-b^3)^2-a*(a^3+2*b^3)*(a^3-b^3))*hc
  ring

/-- Polynomial conservation remains valid even at primes of bad reduction. -/
theorem on_curve (a b c n : ℤ) (hc : a^3+b^3=n*c^3) :
    (first a b)^3+(second a b)^3=n*(denominator a b c)^3 := by
  unfold first second denominator
  linear_combination (3*a*b*(a^6+a^3*b^3+b^6))^3*hc

private theorem crosses {p x y U V W : ℤ} (pz : p≠0) (h1 : p*U=x*W) (h2 : p*V=y*W) : x*V=y*U := by
  apply mul_left_cancel₀ pz
  linear_combination x*h2-y*h1

private theorem residue_at_denominator {q : ℕ} [Fact q.Prime] {a b c n : ℤ}
    (hc : a^3+b^3=n*c^3) (prim : Primitive a b c) (div : (q:ℤ)∣c) :
    (first a b:ZMod q)≠0 ∧ (first a b:ZMod q)+(second a b:ZMod q)=0 ∧ (denominator a b c:ZMod q)=0 := by
  have cz : (c:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 div
  have ae : (a:ZMod q)^3= -(b:ZMod q)^3 := by
    have e := congrArg (Int.castRingHom (ZMod q)) hc
    simp [cz] at e; linear_combination e
  have bz : (b:ZMod q)≠0 := by
    intro e
    have ea : (a:ZMod q)=0 := by simpa [e] using ae
    exact prim q Fact.out ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 ea) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 e) div
  have U : (first a b:ZMod q)= -(b:ZMod q)^9 := by
    unfold first; push_cast
    linear_combination (-(a:ZMod q)^6+4*(a:ZMod q)^3*(b:ZMod q)^3+2*(b:ZMod q)^6)*ae
  have V : (second a b:ZMod q)=(b:ZMod q)^9 := by
    unfold second; push_cast
    linear_combination ((a:ZMod q)^6+5*(a:ZMod q)^3*(b:ZMod q)^3-2*(b:ZMod q)^6)*ae
  exact ⟨U ▸ neg_ne_zero.mpr (pow_ne_zero _ bz),by rw [U,V]; ring,by simp [denominator,cz]⟩

/-- Every primitive third of a rational nonrational-flex point with prime
denominator has unit denominator. This deduction needs neither good reduction
nor an assumption on the prime divisors of the curve's coefficient. -/
theorem integral_third {p : ℕ} (hp : p.Prime) {n x y w a b c : ℤ}
    (hc : a^3+b^3=(n-w^3)*c^3) (prim : Primitive a b c) (transverse : ¬(p:ℤ)∣x+y)
    (h1 : (p:ℤ)*first a b=x*denominator a b c) (h2 : (p:ℤ)*second a b=y*denominator a b c) :
    (c=1 ∨ c= -1) ∧ IsSumOfThreeCubes n := by
  have cp : c.natAbs=1 := by
    by_contra ne
    obtain ⟨q,qp,div⟩ := Nat.exists_prime_and_dvd ne
    let : Fact q.Prime := ⟨qp⟩
    have cd : (q:ℤ)∣c := Int.natAbs_dvd_natAbs.mp (by simpa using div)
    obtain ⟨U,hUV,W⟩ := residue_at_denominator hc prim cd
    have ph : (p:ZMod q)=0 := by
      have e := congrArg (Int.castRingHom (ZMod q)) h1
      simp [W] at e; exact e.resolve_right U
    have eqp : q=p := (Nat.prime_dvd_prime_iff_eq qp hp).1 ((CharP.cast_eq_zero_iff (ZMod q) q p).1 ph)
    subst p
    have cross := congrArg (Int.castRingHom (ZMod q)) (crosses (by exact_mod_cast qp.ne_zero) h1 h2)
    simp only [map_mul] at cross
    have vanish : ((x+y:ℤ):ZMod q)=0 := by
      apply (mul_eq_zero.mp (show ((x+y:ℤ):ZMod q)*(first a b:ZMod q)=0 by
        push_cast; linear_combination (x:ZMod q)*hUV-cross)).resolve_right U
    exact transverse ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 vanish)
  have hunit : c=1 ∨ c= -1 := by omega
  refine ⟨hunit,?_⟩
  rcases hunit with rfl|rfl
  · exact ⟨a,b,w,by linear_combination -hc⟩
  · exact ⟨-a,-b,w,by linear_combination hc⟩

/-- A primitive affine ratio producing a nonrational flex by tripling yields
an element of multiplicative order nine in the residue field. -/
private theorem ninth_root {p : ℕ} (hp : p.Prime) (big : 5≤p) {a b c g x y : ℤ}
    (ab : IsCoprime a b) (pc : ¬(p:ℤ)∣c) (gn : g≠0) (nonflex : ¬(p:ℤ)∣x+y)
    (h1 : (p:ℤ)*g*first a b=x*denominator a b c) (h2 : (p:ℤ)*g*second a b=y*denominator a b c) : 9∣p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have pz : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have p0 : ((p:ℤ):ZMod p)=0 := by simp
  have p3 : (3:ZMod p)≠0 := by
    intro e; have v := (CharP.cast_eq_zero_iff (ZMod p) p 3).1 e
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p)) v
  have xy : (x:ZMod p)+(y:ZMod p)≠0 := by
    intro e; apply nonflex; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; exact e)
  have cz : (c:ZMod p)≠0 := fun e => pc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e)
  have cross := congrArg (Int.castRingHom (ZMod p)) (crosses (mul_ne_zero pz gn) h1 h2)
  simp only [map_mul] at cross
  have common : ¬((a:ZMod p)=0 ∧ (b:ZMod p)=0) := by
    rintro ⟨ea,eb⟩
    obtain ⟨u,v,e⟩ := ab
    have em := congrArg (Int.castRingHom (ZMod p)) e
    simp [ea,eb] at em
  have az : (a:ZMod p)≠0 := by
    intro e
    have bz := fun h => common ⟨e,h⟩
    have eq : ((x:ZMod p)+(y:ZMod p))*(b:ZMod p)^9=0 := by
      unfold first second at cross
      simp [e] at cross
      linear_combination -cross
    exact (mul_ne_zero xy (pow_ne_zero _ bz)) eq
  have bz : (b:ZMod p)≠0 := by
    intro e
    have eq : ((x:ZMod p)+(y:ZMod p))*(a:ZMod p)^9=0 := by
      unfold first second at cross
      simp [e] at cross
      linear_combination cross
    exact (mul_ne_zero xy (pow_ne_zero _ az)) eq
  have W : (denominator a b c:ZMod p)=0 := by
    have e1 := congrArg (Int.castRingHom (ZMod p)) h1
    have e2 := congrArg (Int.castRingHom (ZMod p)) h2
    have ex : (x:ZMod p)*(denominator a b c:ZMod p)=0 := by simpa [p0] using e1.symm
    have ey : (y:ZMod p)*(denominator a b c:ZMod p)=0 := by simpa [p0] using e2.symm
    exact (mul_eq_zero.mp (show ((x:ZMod p)+y)*(denominator a b c:ZMod p)=0 by linear_combination ex+ey)).resolve_left xy
  have norm : (a:ZMod p)^6+(a:ZMod p)^3*(b:ZMod p)^3+(b:ZMod p)^6=0 := by
    unfold denominator at W; push_cast at W
    exact (mul_eq_zero.mp W).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero p3 az) bz) cz)
  let r := (a:ZMod p)/b
  have rn : r≠0 := div_ne_zero az bz
  have poly : r^6+r^3+1=0 := by dsimp [r]; field_simp; linear_combination norm
  have ninth : r^9=1 := by linear_combination (r^3-1)*poly
  have third : r^3≠1 := by intro e; apply p3; linear_combination poly-(r^3+2)*e
  have ho : orderOf r=9 := orderOf_eq_prime_pow (p:=3) (n:=1) third ninth
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one rn

/-- The prime denominator of a triple lying at a nonrational flex must be
1 modulo 9. This includes imprimitive pairs `(a,b)` in the preimage. -/
theorem prime_of_three_division {p : ℕ} (hp : p.Prime) (big : 5≤p) {n x y w a b c : ℤ}
    (hc : a^3+b^3=(n-w^3)*c^3) (prim : Primitive a b c) (transverse : ¬(p:ℤ)∣x+y)
    (W : denominator a b c≠0)
    (h1 : (p:ℤ)*first a b=x*denominator a b c) (h2 : (p:ℤ)*second a b=y*denominator a b c) : 9∣p-1 := by
  have C := (integral_third hp hc prim transverse h1 h2).1
  have pc : ¬(p:ℤ)∣c := by
    rintro div
    have d : (p:ℤ)∣1 := by rcases C with rfl|rfl <;> simpa using div
    exact hp.not_dvd_one (by exact_mod_cast d)
  have hg : 0<Int.gcd a b := by
    by_contra! neg; have div := Int.gcd_dvd_left a b
    rw [show Int.gcd a b=0 by omega] at div
    obtain rfl : a=0 := by simpa using div
    exact W (by simp [denominator])
  obtain ⟨g,A,B,gp,hab,ga,gb⟩ := Int.exists_gcd_one' hg
  have gn : (g:ℤ)≠0 := by positivity
  have cancel := pow_ne_zero 8 gn
  apply ninth_root hp big (a:=A) (b:=B) (Int.isCoprime_iff_gcd_eq_one.2 hab) pc gn transverse <;> apply mul_left_cancel₀ cancel
  · rw [ga,gb] at h1; unfold first denominator at h1 ⊢; linear_combination h1
  · rw [ga,gb] at h2; unfold second denominator at h2 ⊢; linear_combination h2

end ThreeCubesResearch.SplitPrimeThreeDivision
