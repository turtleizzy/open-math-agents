module

public import RadialDeckObstruction
public import RadialPlaneComposition
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Local and lattice calculations in the cyclic image obstruction at 2. -/
namespace ThreeCubesResearch.RadialCyclicObstruction
open RadialDeckObstruction (cubes)
open RadialPlaneComposition (Form)

public def normalDisc {K : Type*} [CommRing K] (a b c : K) :=
  (a^3+b^3+c^3)^2-4*(a^3*b^3+b^3*c^3+c^3*a^3)
public def dot {K : Type*} [CommRing K] (a b c i j k : K) := a*i+b*j+c*k

@[expose] public def toTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _
@[expose] public def eightToTwo : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide) _
private def Primitive (a b c : ZMod 4) := ¬(toTwo a=0 ∧ toTwo b=0 ∧ toTwo c=0)

private theorem normal_rows : ∀ a b c : ZMod 4, Primitive a b c →
    toTwo (normalDisc a b c)=0 →
    (∀ i j k : ZMod 4, Primitive i j k → cubes i j k=0 → dot a b c i j k≠0) ∨
    (∀ x y z : ZMod 4, cubes x y z=2 → dot a b c x y z≠0) := by
  unfold Primitive; decide +kernel

private theorem target_even : ∀ d : ZMod 4, toTwo d=0 → d^3=0 := by decide +kernel

private theorem target_odd : ∀ e : ZMod 4, toTwo e≠0 → 2*e^3=2 := by decide +kernel

private theorem primitive_cast {a b c : ℤ} (h : ¬((2:ℤ)∣a ∧ (2:ℤ)∣b ∧ (2:ℤ)∣c)) :
    Primitive (a:ZMod 4) b c := by
  dsimp [Primitive]
  simp only [map_intCast]
  exact fun ⟨x,y,z⟩ => h ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 x,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 y,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z⟩

/-- Every radial plane through such two points automatically has odd
normalized discriminant, even if both numerator triples share a parity pattern. -/
public theorem odd_normal {n d e a b c i j k x y z : ℤ} (rn : (n:ZMod 4)=2) (de : (2:ℤ)∣d)
    (ep : ¬(2:ℤ)∣e) (ln : ¬((2:ℤ)∣a ∧ (2:ℤ)∣b ∧ (2:ℤ)∣c))
    (ip : ¬((2:ℤ)∣i ∧ (2:ℤ)∣j ∧ (2:ℤ)∣k))
    (hP : cubes i j k=n*d^3) (hQ : cubes x y z=n*e^3)
    (pP : dot a b c i j k=0) (pQ : dot a b c x y z=0) : ¬(2:ℤ)∣normalDisc a b c := by
  intro bad
  have hn : toTwo (normalDisc (a:ZMod 4) b c)=0 := by
    simpa [normalDisc,show toTwo 4=(4:ZMod 2) by decide] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 bad
  have Pe := congrArg (Int.castRingHom (ZMod 4)) hP
  have Qe := congrArg (Int.castRingHom (ZMod 4)) hQ
  have hp : cubes (i:ZMod 4) j k=0 := by
    have hd : toTwo (d:ZMod 4)=0 := by
      simpa only [map_intCast] using (ZMod.intCast_zmod_eq_zero_iff_dvd d 2).2 de
    simpa [cubes,rn,target_even _ hd] using Pe
  have he : toTwo (e:ZMod 4)≠0 := by
    simpa only [map_intCast] using fun h => ep ((ZMod.intCast_zmod_eq_zero_iff_dvd e 2).1 h)
  have hq : cubes (x:ZMod 4) y z=2 := by
    simpa [cubes,rn,target_odd _ he] using Qe
  rcases normal_rows _ _ _ (primitive_cast ln) hn with H | H
  · exact H _ _ _ (primitive_cast ip) hp (by simpa [dot] using congrArg (Int.castRingHom (ZMod 4)) pP)
  · exact H _ _ _ hq (by simpa [dot] using congrArg (Int.castRingHom (ZMod 4)) pQ)

public theorem flex_disc {K : Type*} [CommRing K] (a b : K) :
    normalDisc a a b=b^3*(b^3-4*a^3) := by dsimp [normalDisc]; ring

public theorem flex_hessian {K : Type*} [CommRing K] (a b u w : K) :
    (Form.restrict 1 (-1) 0 0 b (-a)).hess u w=b^2*u^2-b^3*u*w+b*a^3*w^2 := by
  dsimp [Form.restrict,Form.hess]
  ring

private theorem five_residue : ∀ a b t : ZMod 8, eightToTwo a≠0 → eightToTwo b≠0 →
    eightToTwo t≠0 → normalDisc a a b*t^2=5 := by decide +kernel

private theorem five_nonsquare : ∀ x y : ZMod 8, y^2=x^3+5 → eightToTwo x≠0 := by decide +kernel

private theorem bad_even : ∀ a b u w : ZMod 4, toTwo a=0 → toTwo b≠0 →
    cubes u (b*w-u) (-a*w)=2 → toTwo (b^2*u^2-b^3*u*w+b*a^3*w^2)≠0 := by decide +kernel

public theorem flex_odd_residue (a b t x y : ZMod 8) (ha : eightToTwo a≠0) (hb : eightToTwo b≠0)
    (ht : eightToTwo t≠0) (he : y^2=x^3+normalDisc a a b*t^2) : eightToTwo x≠0 :=
  five_nonsquare x y ((five_residue a b t ha hb ht) ▸ he)

public theorem flex_even_residue (a b u w : ZMod 4) (ha : toTwo a=0) (hb : toTwo b≠0)
    (he : cubes u (b*w-u) (-a*w)=2) : toTwo (b^2*u^2-b^3*u*w+b*a^3*w^2)≠0 :=
  bad_even a b u w ha hb he

/-- For an odd abscissa, the standard duplication numerator is odd and the
unsquared ordinate denominator 2y is divisible by four. -/
public theorem doubling_residue : ∀ x y K : ZMod 4, toTwo x≠0 → toTwo K≠0 → y^2=x^3+K →
    toTwo (x*(x^3-8*K))≠0 ∧ 2*y=0 := by decide +kernel

/-- With the integral lift as first basis direction modulo two, the
Hessian is odd whenever the normal has odd coordinate sum. -/
public theorem lifted_hessian_odd : ∀ r s t i j k : ZMod 2, cubes r s t=0 →
    normalDisc (s*k-t*j) (t*i-r*k) (r*j-s*i)≠0 →
    (r^2*i+s^2*j+t^2*k)^2-(cubes r s t)*(r*i^2+s*j^2+t*k^2)≠0 := by decide +kernel

@[expose] public def toThree : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) _

public theorem three_boundary : ∀ a b c : ZMod 9, cubes a b c=0 →
    ¬(toThree a=0 ∧ toThree b=0 ∧ toThree c=0) →
    toThree a≠toThree b ∧ toThree b≠toThree c ∧ toThree c≠toThree a := by decide +kernel

public theorem three_span : ∀ a b c r s t : ZMod 3, r≠s → s≠t → t≠r →
    a+b+c=0 → dot a b c r s t=0 → a=b ∧ b=c := by decide +kernel

public theorem three_ordinate (a b c d : ℤ) (ha : (3:ℤ)∣a) (hb : (3:ℤ)∣b) (hd : (3:ℤ)∣d) :
    (27:ℤ)∣3*a*b*c-a^2*d-2*b^3 := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨k,rfl⟩ := hd
  exact ⟨i*j*c-i^2*k-2*j^3,by ring⟩

public theorem inverse_tangent_rows :
    cubes (2:ℤ) 8 8-114=918 ∧ dot (-36:ℤ) 19 35 (2^2) (8^2) (8^2)-342=2970 ∧
    6*(2:ℤ)*8*(2*19-8*(-36))=31296 ∧ (27:ℤ)∣918 ∧ (27:ℤ)∣2970 ∧ ¬(9:ℤ)∣31296 ∧
    cubes (2:ℤ) 5 11-114=1350 ∧ dot (-2555:ℤ) (-1026) 2609 (2^2) (5^2) (11^2)-342=279477 ∧
    6*(2:ℤ)*5*(2*(-1026)-5*(-2555))=643380 ∧
    (27:ℤ)∣1350 ∧ (27:ℤ)∣279477 ∧ ¬(9:ℤ)∣643380 := by decide +kernel

/-- The coset argument for a covering of degree three. The dual isogeny
supplies the triple-multiple hypothesis on its rational-point image. -/
public theorem generator_lifts_up_to_sign {E : Type*} [AddCommGroup E] (H : AddSubgroup E)
    (g : E) (m k a b : ℤ) (bez : a*m+b*k=1) (triple : ∀ q : E, (3:ℤ)•q∈H)
    (diff : k•g-m•g∈H) : g-m•g∈H ∨ -g-m•g∈H := by
  have mult (z : ℤ) (hz : (3:ℤ)∣z) : z•g∈H := by
    obtain ⟨r,rfl⟩ := hz
    rw [mul_zsmul]
    exact triple (r•g)
  by_cases hm : (3:ℤ)∣m
  · have hm' := mult m hm
    have hk : k•g∈H := by simpa using H.add_mem diff hm'
    have comb := H.add_mem (H.zsmul_mem hm' a) (H.zsmul_mem hk b)
    rw [←mul_zsmul,←mul_zsmul,←add_zsmul,bez,one_zsmul] at comb
    exact Or.inl (H.sub_mem comb hm')
  by_cases hp : (3:ℤ)∣1-m
  · exact Or.inl (by simpa only [sub_eq_add_neg,add_zsmul,one_zsmul,neg_zsmul] using mult (1-m) hp)
  · have hn : (3:ℤ)∣-1-m := by omega
    exact Or.inr (by simpa only [sub_eq_add_neg,add_zsmul,one_zsmul,neg_zsmul] using mult (-1-m) hn)

/-- A squarefree target in the same 36-class as 114 has an exact
denominator-three point obtained by a tangent with all coordinates changing. -/
public theorem squarefree_three_control :
    cubes (-106:ℤ) 149 41=2185854 ∧ 2185854=2*3*11*33119 ∧
    dot ((-106:ℤ)^2) (149^2) (41^2) (-37) 16 36=0 ∧
    dot (-106:ℤ) 149 41 ((-37)^2) (16^2) (36^2)= -53834 ∧
    cubes (-37:ℤ) 16 36=99 ∧ dot (428:ℤ) 209 347 (-106) 149 41=0 ∧
    dot (428:ℤ) 209 347 (-37) 16 36=0 ∧
    normalDisc (428:ℤ) 209 347= -4*3*349*33119*5551319 ∧
    (3:ℤ)*(-106)+4894*(-37)= -181396 ∧ (3:ℤ)*149+4894*16=78751 ∧
    (3:ℤ)*41+4894*36=176307 ∧
    cubes (-181396:ℤ) 78751 176307=2185854*3^3 ∧ ¬(3:ℤ)∣78751 := by decide +kernel

end ThreeCubesResearch.RadialCyclicObstruction
