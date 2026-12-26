import Dec26ThuePellCancellation
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ThreeCubesResearch.Dec26ThuePellCancellation

private theorem root_mod {p : ℕ} (hp : p.Prime) (hs : p%3=1) : ∃ r : ZMod p, r^2+r+1=0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 (by rw [Fintype.card_units,ZMod.card]; omega)
  have ep : u^3=1 := by rw [←hu]; exact pow_orderOf_eq_one _
  have eu : (u:ZMod p)≠1 := by
    intro h; have h1 : u=1 := Units.ext h
    simp [h1] at hu
  have e : (u:ZMod p)^3=1 := congrArg (fun q : (ZMod p)ˣ => (q:ZMod p)) ep
  refine ⟨u,(mul_eq_zero.mp (show ((u:ZMod p)-1)*((u:ZMod p)^2+u+1)=0 by linear_combination e)).resolve_left (sub_ne_zero.mpr eu)⟩

/-- A square grid with sides `⌊√p⌋+1` supplies a nonzero Eisenstein norm
divisible by `p` and smaller than `3p`. Since `2p` is impossible modulo 3,
this gives norm `p`. This is the norm step of `SplitPrimeDouble.oriented_norm`. -/
private theorem split_norm {p : ℕ} (hp : p.Prime) (hs : p%3=1) :
    ∃ a b : ℤ, (p:ℤ)=a^2+a*b+b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := root_mod hp hs
  let d := p.sqrt
  let f (v : Fin (d+1) × Fin (d+1)) : ZMod p := (v.1.val:ZMod p)-r*v.2.val
  obtain ⟨i,j,neq,coll⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [d] using Nat.lt_succ_sqrt p)
  let a : ℤ := (i.1.val:ℤ)-j.1.val
  let b : ℤ := (i.2.val:ℤ)-j.2.val
  have nz : ¬(a=0 ∧ b=0) := by
    rintro ⟨h,k⟩; apply neq; apply Prod.ext <;> apply Fin.ext <;> dsimp [a,b] at h k <;> omega
  have em : (a:ZMod p)=r*(b:ZMod p) := by dsimp [f] at coll; dsimp [a,b]; push_cast; linear_combination coll
  have div : (p:ℤ)∣a^2+a*b+b^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; rw [em]; linear_combination (b:ZMod p)^2*hr)
  have pos : 0<a^2+a*b+b^2 := by
    by_contra! h
    apply nz; constructor <;> nlinarith [sq_nonneg (a+b),sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  have ds : d*d<p := (Nat.sqrt_le p).lt_of_ne fun h => (Int.prime_iff_natAbs_prime.2 (by simpa using hp) : Prime (p:ℤ)).not_isSquare ⟨(d:ℤ),by exact_mod_cast h.symm⟩
  have dd : (d:ℤ)*(d:ℤ)<p := by exact_mod_cast ds
  have i1:=i.1.isLt; have i2:=i.2.isLt; have j1:=j.1.isLt; have j2:=j.2.isLt
  have ha : |a|≤d := by dsimp [a]; rw [abs_le]; omega
  have hb : |b|≤d := by dsimp [b]; rw [abs_le]; omega
  have aa := mul_self_le_mul_self (abs_nonneg a) ha
  have bb := mul_self_le_mul_self (abs_nonneg b) hb
  rw [abs_mul_abs_self] at aa bb
  have less : a^2+a*b+b^2<3*(p:ℤ) := by nlinarith [sq_nonneg (a-b)]
  obtain ⟨e,he⟩ := div
  have el : 0<e := by by_contra! le; have := mul_nonpos_of_nonneg_of_nonpos (show 0≤(p:ℤ) by positivity) le; omega
  have eh : e<3 := by by_contra! le; nlinarith only [less,he,mul_nonneg (show 0≤(p:ℤ) by positivity) (sub_nonneg.mpr le)]
  have pe : (p:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff p 1 3).2 hs
  have eq : (p:ℤ)=a^2+a*b+b^2 := by
    rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
    · omega
    · have em := congrArg (Int.castRingHom (ZMod 3)) he
      have no : ∀ u v : ZMod 3, u^2+u*v+v^2≠2 := by decide +kernel
      exact (no a b (by simpa [pe] using em)).elim
  exact ⟨a,b,eq⟩

/- The following Pell input comes from `CubicGapPell`, without importing its unrelated cubic-pencil dependencies. -/
private theorem nonsquare_mul_square {D m : ℤ} (ns : ¬IsSquare D) (hm : m≠0) :
    ¬IsSquare (D*m^2) := by
  rintro ⟨z,hz⟩
  have div : m^2∣z^2 := ⟨D,by linear_combination -hz⟩
  obtain ⟨k,hk⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp div
  apply ns
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  rw [hk] at hz
  linear_combination hz

/-- A large positive Pell automorphism which acts as the identity modulo `M`.
Applying Pell's theorem at `D*(M*k)^2` and squaring the unit simultaneously
gives the desired size and fixes both residues. -/
private theorem large_solution {D M : ℤ} (hD : 0<D) (ns : ¬IsSquare D) (hM : 0<M) (H : ℤ) :
    ∃ x y : ℤ, x^2-D*y^2=1 ∧ H<y ∧ 0<y ∧ y<x ∧ M∣x-1 ∧ M∣y := by
  let k := |H|+1
  let m := M*k
  have hk : 0<k := by dsimp [k]; positivity
  have hm : 0 < m := mul_pos hM hk
  have dn : 0<D*m^2 := mul_pos hD (sq_pos_of_ne_zero hm.ne')
  obtain ⟨p,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare dn (nonsquare_mul_square ns hm.ne')
  have norm := p.prop
  let u := p.x
  let v := m*p.y
  have hu : 1<u := hx
  have hv : 0<v := mul_pos hm hy
  have hnorm : u^2-D*v^2=1 := by dsimp [u,v]; linear_combination norm
  let x := 2*u^2-1
  let y := 2*u*v
  have eqn : x^2-D*y^2=1 := by dsimp [x,y]; linear_combination 4*u^2*hnorm
  have lm : k ≤ m := by dsimp [m]; nlinarith [mul_le_mul_of_nonneg_right (show 1≤M by omega) hk.le]
  have lv : m≤v := by dsimp [v]; nlinarith [mul_le_mul_of_nonneg_left (show 1≤p.y by omega) hm.le]
  have vy : v≤y := by dsimp [y]; nlinarith [mul_le_mul_of_nonneg_right (show 1≤u by omega) hv.le]
  have yy : 0<y := lt_of_lt_of_le hv vy
  have xx : 0<x := by dsimp [x]; nlinarith [sq_nonneg (u-1)]
  have xy : y<x := by
    by_contra! h
    have hh := pow_le_pow_left₀ xx.le h 2
    nlinarith [mul_le_mul_of_nonneg_right (show 1≤D by omega) (sq_nonneg y)]
  refine ⟨x,y,eqn,?_,yy,xy,?_,?_⟩
  · dsimp [k] at lm; linarith [le_abs_self H]
  · refine ⟨2*D*M*k^2*p.y^2,?_⟩
    dsimp [x,u,m] at norm ⊢
    linear_combination 2*norm
  · exact ⟨2*u*k*p.y,by dsimp [y,v,m]; ring⟩


theorem split_seed {p : ℕ} (hp : p.Prime) (hs : p % 3 = 1) :
    ∃ c x a : ℤ, c ≠ 0 ∧ Compatible p c x a := by
  obtain ⟨u,v,he⟩ := split_norm hp hs
  let h : ℤ := u
  let b : ℤ := -v
  let L := 2*h^3+2*b^3-3*h^2*b-3*h*b^2
  let J := 3*h*b*(h-b)
  have hn : L^2+3*J^2=4*(p:ℤ)^3 := by rw [he]; dsimp [L,J,h,b]; ring
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have np : (2*(p:ℤ)) ≠ 0 := by exact mul_ne_zero (by decide) pp.ne_zero
  have ns := nonsquare_mul_square pp.not_isSquare np
  have jnz : J ≠ 0 := by
    intro hj
    apply ns
    refine ⟨L, ?_⟩
    rw [hj] at hn
    linear_combination -hn
  exact ⟨_,_,_,mul_ne_zero (by decide : (3:ℤ)≠0) jnz, eisenstein_seed _ _ _ hn⟩

/-- The old and new differences can grow without bound with the sum fixed.
The starting differences can simultaneously be retained modulo a chosen M. -/
theorem unbounded {p : ℕ} (hp : p.Prime) {c x a : ℤ}
    (h : Compatible p c x a) (hx : 0 < x) (ha : 0 ≤ a)
    (M H : ℤ) (hM : 0 < M) :
    ∃ X A : ℤ, H < A ∧ Compatible p c X A ∧ M ∣ X-x ∧ M ∣ A-a := by
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have ns : ¬ IsSquare ((p:ℤ)^3) := by
    convert nonsquare_mul_square pp.not_isSquare pp.ne_zero using 1
    ring
  have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
  obtain ⟨t,r,eqn,hr,hrpos,hrt,⟨v,hv⟩,⟨w,hw⟩⟩ :=
    large_solution (show (0:ℤ)<(p:ℤ)^3 by positivity) ns hM H
  refine ⟨_,_,?_,pell_step _ _ _ _ _ _ h eqn,?_,?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (show 1≤x by omega) hrpos.le
    have h2 := mul_nonneg (show 0≤t by omega) ha
    linarith
  · refine ⟨v*x+(p:ℤ)^3*w*a,?_⟩
    linear_combination x*hv + (p:ℤ)^3*a*hw
  · refine ⟨w*x+v*a,?_⟩
    linear_combination a*hv+x*hw


#print axioms split_seed
#print axioms unbounded

end ThreeCubesResearch.Dec26ThuePellCancellation
