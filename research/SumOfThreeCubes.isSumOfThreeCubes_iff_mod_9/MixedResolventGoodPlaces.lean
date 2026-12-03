import MixedResolventSmallPlaces
import TotalSumGoodPlaces
import InertPrimeCancellation

/-! Local solubility of the integral chord construction with its first
coordinate prescribed, at primes at least five. -/
namespace ThreeCubesResearch.MixedResolventGoodPlaces
open Polynomial MixedResolventSmallPlaces

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def Fiber {R : Type*} [CommRing R] (n m : R) : Prop := ∃ u k : R, f m u k = n

theorem integral_mark {R : Type*} [CommRing R] (m u k : R) :
    let r := 2*u+m*k
    (u-m*k+3*r*k^3)^3 + (u+2*m*k-3*r*k^3)^3 + (m-3*r*k^2)^3 = f m u k := by
  unfold f
  dsimp
  ring

private theorem inverse {p : ℕ} [Fact p.Prime] {a : ℤ}
    (h : (a : ZMod p) ≠ 0) : ∃ b : ℤ_[p], (a : ℤ_[p])*b=1 := by
  have pp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using (Fact.out : p.Prime))
  have cop := (pp.coprime_iff_not_dvd.2 (fun v => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 v))).symm
  obtain ⟨b,e⟩ := isUnit_iff_dvd_one.mp (PadicInt.isUnit_iff.2 (PadicInt.norm_intCast_eq_one_iff.2 cop))
  exact ⟨b,e.symm⟩

private theorem small_nonzero {p a : ℕ} [Fact p.Prime] (ha : 0<a) (hap : a<p) :
    (a : ZMod p) ≠ 0 := fun e => (Nat.not_dvd_of_pos_of_lt ha hap) ((ZMod.natCast_eq_zero_iff a p).mp e)

private theorem of_plane {p : ℕ} [Fact p.Prime] {m n : ℤ} (hp : 5≤p)
    (hm : (m : ZMod p) ≠ 0)
    (plane : ∃ x y : ℤ_[p], TotalSumSpectralStrip.cubic (0 : ℤ_[p]) x y = (3*(n-m^3) : ℤ)) :
    Fiber (n : ℤ_[p]) (m : ℤ_[p]) := by
  obtain ⟨a,ha⟩ := inverse (p:=p) (a:=3) (by
    exact_mod_cast small_nonzero (p:=p) (a:=3) (by decide) (by omega))
  obtain ⟨b,hb⟩ := inverse hm
  norm_cast at ha
  obtain ⟨x,y,hxy⟩ := plane
  let u := a*(x-y)
  let k := a*b*(x+2*y)
  have U : 3*u=x-y := by dsimp [u];linear_combination (x-y)*ha
  have V : 3*(m : ℤ_[p])*k=x+2*y := by
    dsimp [k]
    linear_combination (x+2*y)*((m : ℤ_[p])*b*ha+hb)
  have hthree : (3 : ℤ_[p]) ≠ 0 := by norm_num
  have L : 2*u+(m : ℤ_[p])*k=x := by
    apply mul_left_cancel₀ hthree
    linear_combination 2*U+V
  have M : u-(m : ℤ_[p])*k= -y := by
    apply mul_left_cancel₀ hthree
    linear_combination U-V
  have N : u+2*(m : ℤ_[p])*k=x+y := by
    apply mul_left_cancel₀ hthree
    linear_combination U+2*V
  refine ⟨u,k,?_⟩
  unfold f
  rw [L,M,N]
  unfold TotalSumSpectralStrip.cubic at hxy
  push_cast at hxy
  apply mul_left_cancel₀ hthree
  linear_combination hxy

theorem unit_large {p : ℕ} [Fact p.Prime] (hp : 11≤p) (n m : ℤ)
    (hm : (m : ZMod p) ≠ 0) : Fiber (n : ℤ_[p]) (m : ℤ_[p]) :=
  of_plane (by omega) hm (by simpa only [Int.cast_zero] using TotalSumGoodPlaces.padic hp 0 (3*(n-m^3)))

theorem unit_five (n m : ℤ) (hm : (m : ZMod 5) ≠ 0) : Fiber (n : ℤ_[5]) (m : ℤ_[5]) := by
  apply of_plane (by decide) hm
  simpa only [Int.cast_zero] using TotalSumGoodPlaces.lift 0 (3*(n-m^3)) (by decide : (3:ZMod 5)≠0)
    (by simpa only [Int.cast_zero] using TotalSumLocalSeeds.uniform_small.2.1 ((3*(n-m^3):ℤ):ZMod 5))

private theorem seven_seeds : ∀ D : ZMod 7, D≠3 → D≠ -3 → TotalSumLocalSeeds.smooth 7 0 (3*D) := by
  decide +kernel

private theorem seven_necessary : ∀ m u k : ZMod 7,
    f m u k-m^3 ≠ 3 ∧ f m u k-m^3 ≠ -3 := by
  unfold f
  decide +kernel

theorem unit_seven_iff (n m : ℤ) (hm : (m : ZMod 7) ≠ 0) :
    Fiber (n : ℤ_[7]) (m : ℤ_[7]) ↔
      (n : ZMod 7)-(m : ZMod 7)^3 ≠ 3 ∧ (n : ZMod 7)-(m : ZMod 7)^3 ≠ -3 := by
  constructor
  · rintro ⟨u,k,e⟩
    have h : f (m : ZMod 7) (PadicInt.toZMod u) (PadicInt.toZMod k) = n := by
      simpa [f,map_ofNat] using congrArg (PadicInt.toZMod (p:=7)) e
    simpa [←h] using seven_necessary (m : ZMod 7) (PadicInt.toZMod u) (PadicInt.toZMod k)
  · rintro ⟨h₁,h₂⟩
    apply of_plane (by decide) hm
    simpa only [Int.cast_zero] using TotalSumGoodPlaces.lift 0 (3*(n-m^3)) (by decide : (3:ZMod 7)≠0)
      (by push_cast;exact seven_seeds ((n : ZMod 7)-(m : ZMod 7)^3) h₁ h₂)

theorem ramified_iff {p : ℕ} [Fact p.Prime] (hp : 5≤p) (n m : ℤ)
    (hm : (m : ZMod p)=0) (hn : (n : ZMod p)≠0) :
    Fiber (n : ℤ_[p]) (m : ℤ_[p]) ↔ ∃ r : ZMod p, 2*r^3=n := by
  constructor
  · rintro ⟨u,k,e⟩
    refine ⟨PadicInt.toZMod u,?_⟩
    have h := congrArg (PadicInt.toZMod (p:=p)) e
    simp [f,map_ofNat,hm] at h
    linear_combination h
  · rintro ⟨r,hr⟩
    have two : (2 : ZMod p)≠0 := small_nonzero (a:=2) (by decide) (by omega)
    have three : (3 : ZMod p)≠0 := small_nonzero (a:=3) (by decide) (by omega)
    have rr : r≠0 := fun z => hn (by simpa [z] using hr.symm)
    let a : ℤ := r.val
    have ha : (a : ZMod p)=r := by simp [a]
    let F : ℤ[X] := C 2*X^3+C (m^3-n)
    have de : F.derivative.eval a=2*3*a^2 := by
      simp [F,derivative_mul,derivative_pow]
      ring
    have ev : F.eval a=2*a^3+(m^3-n) := by simp [F]
    obtain ⟨t,ht,_⟩ := PairSumFibers.hensel_simple F a (by
      rw [ev];push_cast;rw [ha,hm]
      linear_combination hr)
      (by rw [de,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat,ha]
          exact mul_ne_zero (mul_ne_zero two three) (pow_ne_zero _ rr))
    refine ⟨t,0,?_⟩
    simp [F,map_ofNat] at ht
    unfold f
    linear_combination ht

theorem ramified_inert {p : ℕ} [Fact p.Prime] (hp : 5≤p) (inert : p%3=2) (n m : ℤ)
    (hm : (m : ZMod p)=0) (hn : (n : ZMod p)≠0) : Fiber (n : ℤ_[p]) (m : ℤ_[p]) := by
  apply (ramified_iff hp n m hm hn).2
  have two : (2 : ZMod p)≠0 := small_nonzero (a:=2) (by decide) (by omega)
  obtain ⟨r,hr⟩ := (InertPrimeCancellation.cube_bijective inert).2 ((n:ZMod p)/2)
  exact ⟨r,by change r^3=_ at hr;rw [hr];field_simp⟩

end ThreeCubesResearch.MixedResolventGoodPlaces
