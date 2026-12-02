import PrimeDenominatorForms
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Data.ZMod.Units

/-! Primitive zeros modulo p squared of an irreducible integral binary cubic
lie on at most three slope classes outside one fixed nonzero integer. -/
namespace ThreeCubesResearch.SquarefreeCubicLocalRoots
open Polynomial PrimeDenominatorForms

def cubic {K : Type*} [CommRing K] (a b c d t : K) : K :=
  a*t^3+b*t^2+c*t+d

def derivativeValue {K : Type*} [CommRing K] (a b c t : K) : K :=
  3*a*t^2+2*b*t+c

private noncomputable def poly {K : Type*} [CommRing K] (a b c d : K) : K[X] :=
  C a*X^3+C b*X^2+C c*X+C d

private theorem separability_integer {a b c d : ℤ} (ha : a≠0)
    (irr : Irreducible (polynomial a b c d)) :
    ∃ R : ℤ, R≠0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬(p:ℤ)∣R →
      ∀ t : ZMod p, cubic (a:ZMod p) b c d t = 0 → derivativeValue (a:ZMod p) b c t ≠ 0 := by
  let f := poly a b c d
  let g : ℤ[X] := f.derivative
  let ϕ := Int.castRingHom ℚ
  have id : f.map ϕ=polynomial a b c d := by simp [f,poly,ϕ,polynomial]
  have hc : IsCoprime (f.map ϕ) (g.map ϕ) := by
    dsimp only [g]; rw [←derivative_map,id]; exact irr.separable
  have ne := resultant_ne_zero _ _ hc
  change resultant (f.map ϕ) (g.map ϕ) (f.map ϕ).natDegree (g.map ϕ).natDegree ≠ 0 at ne
  rw [natDegree_map_eq_of_injective (show Function.Injective ϕ from Int.cast_injective),
    natDegree_map_eq_of_injective (show Function.Injective ϕ from Int.cast_injective),resultant_map_map] at ne
  have fd : f.natDegree=3 := by dsimp [f,poly]; compute_degree!
  obtain ⟨u,v,_,_,bez⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl (by omega : f.natDegree≠0))
  refine ⟨resultant f g,fun h => ne (by rw [h,map_zero]),?_⟩
  intro p _ good t root critical
  apply good
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  let ev := eval₂RingHom (Int.castRingHom (ZMod p)) t
  have evC (z : ℤ) : ev (C z)=(z:ZMod p) := eval₂_C _ _
  have evX : ev X=t := eval₂_X _ _
  have zeroF : ev f=0 := by simpa only [f,poly,map_add,map_mul,map_pow,evC,evX,cubic] using root
  have g' : g=C (3*a)*X^2 + C (2*b)*X + C c := by
    simp [g,f,poly,derivative_mul,derivative_pow]; ring
  have zeroG : ev g=0 := by
    simp only [g',map_add,map_mul,map_pow,evC,evX,Int.cast_ofNat]
    exact critical
  have h := congrArg ev bez
  simpa only [map_add,map_mul,zeroF,zeroG,zero_mul,zero_add,evC] using h.symm

private def reduce (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) (ZMod p)

private theorem unit_of_reduce {p : ℕ} [Fact p.Prime] (v : ZMod (p^2))
    (hn : reduce p v ≠ 0) : IsUnit v := by
  have prime : p.Prime := Fact.out
  have nd : ¬p∣v.val := by
    intro dv
    apply hn
    have eq : reduce p v=(v.val:ZMod p) := by
      nth_rw 1 [← ZMod.natCast_zmod_val v]
      simp only [map_natCast]
    rw [eq]
    exact (CharP.cast_eq_zero_iff (ZMod p) p v.val).mpr dv
  have u := (ZMod.isUnit_iff_coprime v.val (p^2)).mpr
    (((prime.coprime_iff_not_dvd.mpr nd).symm).pow_right 2)
  simpa using u

def rootsSq (p : ℕ) [Fact p.Prime] (a b c d : ℤ) : Finset (ZMod (p^2)) :=
  Finset.univ.filter fun t => cubic (a:ZMod (p^2)) b c d t = 0

private theorem map_cubic {p : ℕ} {a b c d : ℤ} {x : ZMod (p^2)} :
    reduce p (cubic a b c d x)=cubic (a:ZMod p) b c d (reduce p x) := by
  simp [cubic]

theorem root_count {p : ℕ} [Fact p.Prime] {a b c d : ℤ} (ha : (a:ZMod p)≠0)
    (simple : ∀ t : ZMod p, cubic (a:ZMod p) b c d t = 0 → derivativeValue (a:ZMod p) b c t ≠ 0) :
    (rootsSq p a b c d).card ≤ 3 := by
  classical
  let F := poly (a:ZMod p) (b:ZMod p) (c:ZMod p) (d:ZMod p)
  have deg : F.natDegree=3 := by dsimp [F,poly]; compute_degree!
  have nonzero : F≠0 := by intro h; simp [h] at deg
  have maps (x : ZMod (p^2)) (hx : x∈rootsSq p a b c d) :
      cubic (a:ZMod p) b c d (reduce p x)=0 := by
    rw [←map_cubic]
    rw [(Finset.mem_filter.mp hx).2,map_zero]
  have bound : (rootsSq p a b c d).card ≤ F.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (reduce p)
    · intro x hx
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots nonzero).mpr
      simpa [IsRoot,F,poly,cubic] using maps x hx
    · intro x hx y hy same
      let Q : ZMod (p^2) := a*(x^2+x*y+y^2)+b*(x+y)+c
      have hu : IsUnit Q := by
        apply unit_of_reduce
        have hq : reduce p Q = derivativeValue (a:ZMod p) b c (reduce p y) := by
          simp only [Q,derivativeValue,map_add,map_mul,map_pow,map_intCast,same]; ring
        rw [hq]; exact simple _ (maps y hy)
      have ex := (Finset.mem_filter.mp hx).2
      have ey := (Finset.mem_filter.mp hy).2
      change cubic (a:ZMod (p^2)) b c d x=0 at ex
      change cubic (a:ZMod (p^2)) b c d y=0 at ey
      apply sub_eq_zero.mp
      apply hu.mul_right_cancel
      dsimp [Q,cubic] at *
      linear_combination ex-ey
  exact bound.trans ((Multiset.toFinset_card_le _).trans ((card_roots' F).trans_eq deg))

theorem primitive_slope {p : ℕ} [Fact p.Prime] {a b c d u v : ℤ} (ha : (a:ZMod p)≠0)
    (cop : IsCoprime u v) (div : (p:ℤ)^2∣form a b c d u v) :
    IsUnit (v:ZMod (p^2)) ∧ ∃ r∈rootsSq p a b c d, (u:ZMod (p^2))=r*(v:ZMod (p^2)) := by
  have modSq : ((form a b c d u v:ℤ):ZMod (p^2))=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by exact_mod_cast div)
  have hu : IsUnit (v:ZMod (p^2)) := by
    apply unit_of_reduce
    rw [map_intCast]
    intro hv
    have low := congrArg (reduce p) modSq
    simp only [map_intCast,map_zero] at low
    have first : (a:ZMod p)*(u:ZMod p)^3=0 := by simpa [form,hv] using low
    have uz := (mul_eq_zero.mp first).resolve_left ha
    have z : (u:ZMod p)=0 := by simpa using uz
    obtain ⟨x,y,be⟩ := cop
    have impossible := congrArg (Int.castRingHom (ZMod p)) be
    simp [z,hv] at impossible
  obtain ⟨V,hV⟩ := hu
  let r := (u:ZMod (p^2))*(↑(V⁻¹):ZMod (p^2))
  have slope : (u:ZMod (p^2))=r*(v:ZMod (p^2)) := by
    dsimp [r]; rw [←hV]; simp
  refine ⟨⟨V,hV⟩,r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,slope⟩
  apply (V.isUnit.pow 3).mul_right_cancel
  rw [zero_mul,hV]
  have eq : cubic (a:ZMod (p^2)) b c d r*(v:ZMod (p^2))^3 =
      ((form a b c d u v:ℤ):ZMod (p^2)) := by
    dsimp [form,cubic]; push_cast; rw [slope]; ring
  exact eq.trans modSq

theorem good_slopes {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d)) :
    ∃ E : ℤ, E≠0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬(p:ℤ)∣E →
      ∃ S : Finset (ZMod (p^2)), S.card≤3 ∧ ∀ u v : ℤ, IsCoprime u v →
        (p:ℤ)^2 ∣ form a b c d u v →
          IsUnit (v:ZMod (p^2)) ∧ ∃ r∈S, (u:ZMod (p^2))=r*(v:ZMod (p^2)) := by
  obtain ⟨R,hr,hh⟩ := separability_integer ha irr
  refine ⟨a*R,mul_ne_zero ha hr,?_⟩
  intro p _ good
  have lead : (a:ZMod p)≠0 := fun hz => good
    (dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz) _)
  have sep := hh p (fun hd => good (dvd_mul_of_dvd_right hd _))
  exact ⟨rootsSq p a b c d,root_count lead sep,fun _ _ => primitive_slope lead⟩

#print axioms root_count
#print axioms primitive_slope
#print axioms good_slopes
end ThreeCubesResearch.SquarefreeCubicLocalRoots
