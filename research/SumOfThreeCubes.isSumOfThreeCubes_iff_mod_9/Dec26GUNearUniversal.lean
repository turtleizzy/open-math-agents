import Dec26GUNearPell
import Dec26GUFlexModuli

/-! Three large cubes of either sign of the level, in prescribed
coordinate classes, with a sublinear bound on the level. -/
namespace ThreeCubesResearch.GUNear
open QuadraticIntegralPairFibers

structure Point (M x y z C G H s m : ℤ) : Prop where
  large : H≤ s
  power : m^6≤G*s^5
  rep : ∃ X W Z R : ℤ, X ≡ x [ZMOD M] ∧ W ≡ y [ZMOD M] ∧ Z ≡ z [ZMOD M] ∧
    X+W=s ∧ Z=R-3*s ∧ H≤R ∧ 100*R≤ s ∧
    33*s<10*X ∧ 10*X<35*s ∧ -25*s<10*W ∧ 10*W< -23*s ∧
    m=X^3+W^3+Z^3 ∧ 4*m=4*R^3-C*s

variable {M x y z C s D R G H i m n : ℤ}

theorem sector (hc : 0<C) (hd : 0<D) (q : Q s D R= -C)
    (h : C≤R) (hs : 100*R≤ s) : 28*s<5*D ∧ D<6*s := by
  unfold Q at q
  have hr : 0<R := by omega
  have hsp : 0<s := by omega
  have lo : 105*s^2<3*D^2 := by
    nlinarith [show 0≤R^2 by positivity,
      mul_le_mul_of_nonneg_right hs hsp.le,sq_nonneg R]
  have hi : 3*D^2<108*s^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs hr.le,sq_nonneg s]
  constructor <;> nlinarith

theorem point (hc : 0<C) (hh : 0<H) (hd : 0<D) (p : Track M x y z C s D R)
    (c : Close C G H i s R) :
    ∃ m : ℤ, Point M x y z C G H s m ∧
      (i= -4*H → m< -H) ∧ (i=4*H → H≤ m) := by
  obtain ⟨X,W,Z,a,b,r,dx,dw,dz,eq⟩ := p.output
  obtain ⟨lo,up⟩ := sector hc hd p.form c.cap c.small
  have hs : H≤ s := by have := c.large;have := c.small;omega
  have mx := (Int.modEq_iff_dvd.mpr dx).symm
  have mw := (Int.modEq_iff_dvd.mpr dw).symm
  have mz := (Int.modEq_iff_dvd.mpr dz).symm
  exact ⟨_,⟨hs,c.power _ eq,X,W,Z,R,mx,mw,mz,a,r,c.large,c.small,by omega,by omega,
    by omega,by omega,rfl,eq⟩,fun e => by have := c.neg e;omega,fun e => by
      have := c.pos e;omega⟩

theorem prescribed (hm : 0<M) (x y z : ℤ) :
    ∃ C G : ℤ, 0<C ∧ 0<G ∧ ∀ H : ℤ, 0<H →
      ∃ s m t l : ℤ, Point M x y z C G H s m ∧ Point M x y z C G H t l ∧
        m< -H ∧ H≤l := by
  obtain ⟨C,S,D,R,p⟩ := start hm x y z
  have hc := p.form_pos
  refine ⟨C,gain p.residual C,hc,gain_pos _ hc,fun H hh => ?_⟩
  obtain ⟨s,W,T,hw,b,c⟩ := p.near (i:= -4*H) hh (.inl rfl)
  obtain ⟨t,V,U,hv,f,g⟩ := p.near (i:=4*H) hh (.inr rfl)
  obtain ⟨m,q,mn,_⟩ := point hc hh hw b c
  obtain ⟨l,w,_,lp⟩ := point hc hh hv f g
  exact ⟨s,m,t,l,q,w,mn rfl,lp rfl⟩

theorem Point.modEq (p : Point M x y z C G H s m) (h : x^3+y^3+z^3 ≡ n [ZMOD M]) :
    m ≡ n [ZMOD M] := by
  obtain ⟨_,_,_,_,hx,hy,hz,_,_,_,_,_,_,_,_,rfl,_⟩ := p.rep
  exact (((hx.pow 3).add (hy.pow 3)).add (hz.pow 3)).trans h

theorem all_moduli (hm : 0<M) (h₄ : n%9≠4) (h₅ : n%9≠5) :
    ∃ x y z C G : ℤ, 0<C ∧ 0<G ∧ ∀ H : ℤ, 0<H →
      ∃ s m t l : ℤ, Point M x y z C G H s m ∧ Point M x y z C G H t l ∧
        m ≡ n [ZMOD M] ∧ l ≡ n [ZMOD M] ∧ m< -H ∧ H≤l := by
  obtain ⟨X,Z,_,e⟩ := GUFlex.Moving.seed hm h₄ h₅
  obtain ⟨C,G,hc,hg,move⟩ := prescribed hm X (pairSum n-X) Z
  refine ⟨X,pairSum n-X,Z,C,G,hc,hg,fun H hh => ?_⟩
  obtain ⟨s,m,t,l,b,c,u,v⟩ := move H hh
  exact ⟨s,m,t,l,b,c,b.modEq e,c.modEq e,u,v⟩

#print axioms prescribed
#print axioms all_moduli
end ThreeCubesResearch.GUNear
