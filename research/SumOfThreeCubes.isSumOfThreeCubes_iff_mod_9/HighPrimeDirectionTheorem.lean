import HighPrimeDirectionKernelReal
import PairSumFibers

/-! An actual prime direction of height at least 1,000 times its normalized
leading coefficient, simultaneously real-split and 3-adically split for the
given denominator-three source. -/
noncomputable section
namespace ThreeCubesResearch.HighPrimeDirectionKernel
open Polynomial

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def Hard9 (n : ZMod 9) : Prop := n=2 ∨ n=3 ∨ n=6 ∨ n=7
private instance (n : ZMod 9) : Decidable (Hard9 n) := by unfold Hard9;infer_instance

private def mid {R : Type*} [CommRing R] (a b c u h : R) :=
  a*(2*u-3)+3*b*(u-3)^2+9*c*h^2
private def con {R : Type*} [CommRing R] (a b c u h : R) :=
  (a-9*b)^2+3*b*(2*a-9*b)*u+9*c^2*h
def disc {R : Type*} [CommRing R] (q a b c u h : R) :=
  (mid a b c u h)^2-4*q*(con a b c u h)

theorem disc_eq (q a b c u h : ℤ) :
    disc q a b c u h=(a*(2*u-3)+3*b*(u-3)^2+9*c*h^2)^2-
      4*q*((a-9*b)^2+3*b*(2*a-9*b)*u+9*c^2*h) := rfl

def sourceDisc (v : Row) (a b c : ℤ) : ℤ := disc (v.q:ℤ) a b c v.u v.h

private theorem raw_eq (v : Row) (a b c : ℤ) :
    rawDiscriminant v ⟨a,-a+9*b,3*c⟩ = 9*sourceDisc v a b c := by
  dsimp [rawDiscriminant,dot,squares,sourceDisc,disc,mid,con]; ring

theorem normalize {n a b c : ℤ} (src : a^3+(-a+9*b)^3+(3*c)^3=27*n)
    (unit : ¬(3:ℤ)∣a) (hardn : Hard9 (n:ZMod 9)) :
    ∃ B : Fin 81, ∃ C : Fin 27, hard B.val C.val ∧
      ∃ s t : ℤ, b=a*(B.val:ℤ)+81*s ∧ c=a*(C.val:ℤ)+27*t := by
  have hp : Prime (3:ℤ) := by norm_num
  obtain ⟨k,r,hkr⟩ : IsCoprime a 243 := by
    rw [show (243:ℤ)=3^5 by norm_num]
    exact ((hp.coprime_iff_not_dvd.mpr unit).pow_left (m:=5)).symm
  let B : Fin 81 := ⟨(k*b%81).toNat,by omega⟩
  let C : Fin 27 := ⟨(k*c%27).toNat,by omega⟩
  have hb0 : (B.val:ℤ) = k*b%81 := by dsimp [B];omega
  have hc0 : (C.val:ℤ) = k*c%27 := by dsimp [C];omega
  let s := a*((k*b)/81)+3*r*b
  let t := a*((k*c)/27)+9*r*c
  have hb : b=a*(B.val:ℤ)+81*s := by
    rw [hb0];dsimp [s]
    linear_combination -b*hkr - a*(Int.emod_add_mul_ediv (k*b) 81)
  have hc : c=a*(C.val:ℤ)+27*t := by
    rw [hc0];dsimp [t]
    linear_combination -c*hkr - a*(Int.emod_add_mul_ediv (k*c) 27)
  have hn : n=a^2*b-9*a*b^2+27*b^3+c^3 := by nlinarith only [src]
  have red : (n:ZMod 9)=(a:ZMod 9)^3*((B.val:ZMod 9)+(C.val:ZMod 9)^3) := by
    rw [hn,hb,hc]
    push_cast
    have n9 : (9:ZMod 9)=0 := by decide
    have n27 : (27:ZMod 9)=0 := by decide
    have n81 : (81:ZMod 9)=0 := by decide
    rw [n9,n27,n81];ring
  have hh := (show ∀ a z : ZMod 9, Hard9 (a^3*z) → Hard9 z by decide) (a:ZMod 9)
    ((B.val:ZMod 9)+(C.val:ZMod 9)^3) (red ▸ hardn)
  have eval : (((B.val:ZMod 9)+(C.val:ZMod 9)^3).val)=(B.val+C.val^3)%9 := by
    rw [←Nat.cast_pow,←Nat.cast_add];exact ZMod.val_natCast ..
  refine ⟨B,C,?_,s,t,hb,hc⟩
  rcases hh with z|z|z|z <;> have e := congrArg ZMod.val z <;> rw [eval] at e
  · change (B.val+C.val^3)%9=2 at e; simp [hard,e]
  · change (B.val+C.val^3)%9=3 at e; simp [hard,e]
  · change (B.val+C.val^3)%9=6 at e; simp [hard,e]
  · change (B.val+C.val^3)%9=7 at e; simp [hard,e]

private theorem mod_data (q₀ : ℕ) (u₀ h₀ a b c s t : ℤ) :
    ∃ k : ℤ, disc (q₀:ℤ) a (a*b+81*s) (a*c+27*t) u₀ h₀ =
      a^2 * disc ((q₀:ℤ)%243) 1 b c (u₀%243) (h₀%243)+243*k := by
  let u := u₀
  let h := h₀
  let q : ℤ := q₀
  let M := mid 1 b c u h
  let K := s*(u-3)^2+t*h^2
  let J := -18*a*b*s*u+54*a*b*s+2*a*c*h*t+2*a*s*u-6*a*s+
    27*h*t^2-729*s^2*u+2187*s^2
  have em : mid a (a*b+81*s) (a*c+27*t) u h=a*M+243*K := by dsimp [mid,M,K];ring
  have en : con a (a*b+81*s) (a*c+27*t) u h=a^2*con 1 b c u h+243*J := by dsimp [con,J];ring
  have er : ((disc (q%243) 1 b c (u%243) (h%243) : ℤ) : ZMod 243) =
      (disc q 1 b c u h : ℤ) := by
    dsimp [disc,mid,con]
    push_cast
    simp only [show ∀ x : ℤ, ((x%243:ℤ):ZMod 243)=(x:ZMod 243) from fun x => ZMod.intCast_mod x 243]
  obtain ⟨j,ej⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp er
  have ej' : disc q 1 b c u h = disc (q%243) 1 b c (u%243) (h%243)+243*j := by
    norm_num at ej; omega
  refine ⟨a^2*j+2*a*M*K+243*K^2-4*q*J,?_⟩
  change (mid a (a*b+81*s) (a*c+27*t) u h)^2-4*q*(con a (a*b+81*s) (a*c+27*t) u h)=_
  rw [em,en]
  change M^2-4*q*con 1 b c u h=_ at ej'
  linear_combination a^2*ej'

private theorem square_unit (a k : ℤ) (unit : ¬(3:ℤ)∣a) :
    ∃ z : ℤ_[3], z^2=(a^2+3*k:ℤ) := by
  let f : ℤ[X] := X^2-C (a^2+3*k)
  have fe : ((f.eval a:ℤ):ZMod 3)=0 := by simp [f,show (3:ZMod 3)=0 by decide]
  have fd : ((f.derivative.eval a:ℤ):ZMod 3)≠0 := by
    have an := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).not.mpr unit
    simpa [f,derivative_pow,derivative_X,derivative_C] using
      (mul_ne_zero (by decide : (2:ZMod 3)≠0) an)
  obtain ⟨z,hz,_⟩ := PairSumFibers.hensel_simple f a fe fd
  refine ⟨z,?_⟩
  simp only [f,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] at hz
  exact hz.trans (by simpa only [Int.cast_id] using (map_intCast (algebraMap ℤ ℤ_[3]) (a^2+3*k)))

def residueTest (q : ℕ) (u h : ℤ) (b c : ℕ) : Bool :=
  let D := disc ((q:ℤ)%243) 1 (b:ℤ) (c:ℤ) (u%243) (h%243)
  D%3==1 || D%27==9 || D%243==81

theorem square_test_data (q : ℕ) (u h a : ℤ) (B C : ℕ) (s t : ℤ)
    (unit : ¬(3:ℤ)∣a) (good : residueTest q u h B C) :
    ∃ z : ℤ_[3], z^2=(disc (q:ℤ) a (a*(B:ℤ)+81*s) (a*(C:ℤ)+27*t) u h : ℤ) := by
  let D := disc ((q:ℤ)%243) 1 (B:ℤ) (C:ℤ) (u%243) (h%243)
  obtain ⟨k,eq⟩ := mod_data q u h a (B:ℤ) (C:ℤ) s t
  change disc _ _ _ _ _ _=a^2*D+243*k at eq
  have e : D%3=1 ∨ D%27=9 ∨ D%243=81 := by
    simpa [residueTest,D,disc,mid,con,Bool.or_eq_true,or_assoc] using good
  have lift (g k' : ℤ) (eq' : a^2*D+243*k=g^2*(a^2+3*k')) :
      ∃ z : ℤ_[3], z^2=(disc (q:ℤ) a (a*(B:ℤ)+81*s) (a*(C:ℤ)+27*t) u h : ℤ) := by
    obtain ⟨w,hw⟩ := square_unit a k' unit
    refine ⟨(g:ℤ_[3])*w,?_⟩
    rw [mul_pow,hw,eq,eq'];push_cast;ring
  rcases e with e|e|e
  · apply lift 1 (a^2*(D/3)+81*k)
    have hh : D=1+3*(D/3) := by omega
    linear_combination a^2*hh
  · apply lift 3 (a^2*(D/27)+9*k)
    have hh : D=9+27*(D/27) := by omega
    linear_combination a^2*hh
  · apply lift 9 (a^2*(D/243)+k)
    have hh : D=81+243*(D/243) := by omega
    linear_combination a^2*hh

theorem for_source {n a b c : ℤ} (src : a^3+(-a+9*b)^3+(3*c)^3=27*n)
    (unit : ¬(3:ℤ)∣a) (hn : Hard9 (n:ZMod 9)) :
    ∃ v : Row, 0<sourceDisc v a b c ∧ ∃ z : ℤ_[3], z^2=(sourceDisc v a b c : ℤ) := by
  obtain ⟨B,C,hh,s,t,eb,ec⟩ := normalize src unit hn
  let P : Vec := ⟨a,-a+9*b,3*c⟩
  have ha : a≠0 := fun h => unit (h ▸ dvd_zero _)
  have nz : 0<dot P P := by dsimp [P,dot];nlinarith only [sq_pos_of_ne_zero ha,sq_nonneg (-a+9*b),sq_nonneg (3*c)]
  obtain ⟨v,good,real⟩ := high_prime B C hh P nz
  refine ⟨v,?_,?_⟩
  · change 0<rawDiscriminant v ⟨a,-a+9*b,3*c⟩ at real
    rw [raw_eq] at real; omega
  · rw [eb,ec]
    exact square_test_data v.q v.u v.h a B.val C.val s t unit (by simpa [test,residueTest,disc,mid,con] using good)

theorem exists_high_prime {n a b c : ℤ} (src : a^3+(-a+9*b)^3+(3*c)^3=27*n)
    (unit : ¬(3:ℤ)∣a) (hn : Hard9 (n:ZMod 9)) :
    ∃ (q : ℕ) (u h : ℤ), q.Prime ∧ 1000000<q ∧ u%3≠0 ∧
      u^3+(3-u)^3+(3*h)^3=9*(q:ℤ) ∧
      1000*(q:ℤ) ≤ max (abs u) (max (abs (3-u)) (abs (3*h))) ∧
      0<disc (q:ℤ) a b c u h ∧ ∃ z : ℤ_[3], z^2=(disc (q:ℤ) a b c u h : ℤ) := by
  obtain ⟨v,ht,hs⟩ := for_source src unit hn
  exact ⟨v.q,v.u,v.h,v.prime,v.large,v.primitive,v.sum,v.height,ht,hs⟩

#print axioms exists_high_prime
#print axioms for_source
end ThreeCubesResearch.HighPrimeDirectionKernel
