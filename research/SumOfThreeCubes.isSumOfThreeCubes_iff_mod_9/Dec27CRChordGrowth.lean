import Dec27CRChordPatch
import Dec27CRChordClear

/-! The quartic growth of the level dominates the linear mixed term. -/
namespace ThreeCubesResearch.CubicReturn.Chord

variable {s u h e n x y c d m R : ℤ}

theorem Frame.grow (g : Frame s u h n x y c d m R)
    (he : e=1 ∨ e= -1) (hs : 0<e*s) (hu : 2≤u) (h₁ : 4≤h) (h₂ : u≤h) :
    h<e*n ∧ e*n<e*R ∧ e*n<e*(R-1) := by
  have ep : -1≤e ∧ e≤1 := by omega
  have t : e*c=e+(e*s)*u*h := by rw [g.mid,center]; ring
  have r : e*m=e*c+(e*s)*u*u := by rw [g.common,mark,←g.mid]; ring
  have p : 2≤e*s*u := by nlinarith
  have hc : h≤e*c := by nlinarith
  have hm : e*c≤e*m ∧ e*m≤2*(e*c)+1 := by
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0≤e*s*u by omega)]
  have cs : e*c^3=(e*c)^3 := by rcases he with rfl|rfl <;> ring
  have hR : (e*c)^3≤e*R := by
    rw [←cs]
    have f : 4*(e*R-e*c^3)=e*s*(s^2+3*d^2) := by linear_combination e*g.four
    have nn := mul_nonneg hs.le (show 0 ≤ s^2+3*d^2 by positivity)
    omega
  have hn : e*n=e*R+e-3*(e*m) := by rw [g.level]; ring
  have h₃ : (e*c)^3≥16*(e*c) := by
    rw [show (e*c)^3=(e*c)^2*(e*c) by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by omega)
  have h₄ : e*(R-1)=e*R-e := by ring
  omega

theorem supply {M : ℕ} (ha : n%9≠4) (hb : n%9≠5) (hp : 0<M) :
    ∃ e s u a B : ℤ, (e=1 ∨ e= -1) ∧ 0<e*s ∧ 2≤u ∧ 0<B ∧
      ∀ i : ℤ, 0 ≤ i → ∃ t x y c d m R : ℤ,
        Frame s u (a+B*i) t x y c d m R ∧
        IsCoprime R m ∧ e*t ≡ n [ZMOD M] ∧ i<e*t ∧ 4<e*t ∧
        e*t<e*R ∧ e*t<e*(R-1) := by
  obtain ⟨e,he,h₉⟩ := orient ha hb
  obtain ⟨s,u,a,B,hs,hu,hu₀,hB,all⟩ := extend h₉ he
    (show 0<4*M by omega)
  let j := u+4
  refine ⟨e,s,u,a+B*j,B,he,hs,hu,hB,?_⟩
  intro i hi
  let h := a+B*j+B*i
  have eq : a+B*(j+i)=h := by unfold h; ring
  obtain ⟨hv,ev,cp⟩ := all (j+i)
  rw [eq] at hv ev cp
  obtain ⟨t,x,y,c,d,m,R,g⟩ := build ev
  have h₀ : 4≤h ∧ u≤h ∧ i≤h := by
    unfold h j
    have h₁ := mul_nonneg (show 0≤B-1 by omega) hi
    have h₂ := mul_nonneg (show 0≤B-1 by omega) (show 0≤u+4 by omega)
    constructor
    · nlinarith
    constructor <;> nlinarith
  obtain ⟨lt,le,le'⟩ := g.grow he hs hu h₀.1 h₀.2.1
  refine ⟨t,x,y,c,d,m,R,g,g.coprime (g.common.symm ▸ cp),?_,
    h₀.2.2.trans_lt lt,h₀.1.trans_lt lt,le,le'⟩
  rw [g.value_eq,Nat.cast_mul,Nat.cast_ofNat] at hv
  obtain ⟨k,hk⟩ := hv.dvd
  have e₂ : e^2=1 := by rcases he with rfl|rfl <;> decide
  apply Int.modEq_iff_dvd.mpr
  refine ⟨e*k,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination e*hk-4*n*e₂

#print axioms Frame.grow
#print axioms supply

end ThreeCubesResearch.CubicReturn.Chord
