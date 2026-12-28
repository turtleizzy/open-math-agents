import Dec27CRTaxShape

/-! Pell motion on the conic with every entry of the resulting
four-cube point fixed modulo a prescribed positive integer. -/
namespace ThreeCubesResearch.CubicReturn.Taxicab

def Agree (L : ℤ) (X Y : Row) : Prop :=
  X.x ≡ Y.x [ZMOD L] ∧ X.y ≡ Y.y [ZMOD L] ∧
  X.z ≡ Y.z [ZMOD L] ∧ X.t ≡ Y.t [ZMOD L]

variable {L r s r' s' k k' n : ℤ} {X Y : Row}

theorem Agree.lift (g : Agree L X Y) : G X ≡ G Y [ZMOD L] :=
  (((g.1.pow 3).add (g.2.1.pow 3)).add (g.2.2.1.pow 3)).add (g.2.2.2.pow 3)

theorem combined (V U : Row) (hr : r ≡ r' [ZMOD L]) (hs : s ≡ s' [ZMOD L]) :
    Agree L (comb r s V U) (comb r' s' V U) :=
  ⟨(hr.mul_right _).add (hs.mul_right _),(hr.mul_right _).add (hs.mul_right _),
    (hr.mul_right _).add (hs.mul_right _),(hr.mul_right _).add (hs.mul_right _)⟩

theorem translate (W : Row) (g : Agree L X Y) (hk : k ≡ k' [ZMOD L]) :
    Agree L (comb k 1 W X) (comb k' 1 W Y) :=
  ⟨(hk.mul_right _).add (g.1.mul_left 1),(hk.mul_right _).add (g.2.1.mul_left 1),
   (hk.mul_right _).add (g.2.2.1.mul_left 1),(hk.mul_right _).add (g.2.2.2.mul_left 1)⟩

namespace Seed

variable {q : Seed}

def Point (q : Seed) (n : ℤ) (X : Row) : Prop :=
  ∃ r s k : ℤ, 0<r ∧ 0 ≤ s ∧ r^2-q.D*s^2=1 ∧
    G (comb r s q.V q.U)+3*q.B*k=n ∧ X=q.row r s k

theorem OK.level (g : q.OK) (p : q.Point n X) : G X=n := by
  obtain ⟨r,s,k,_,_,h,hn,rfl⟩ := p
  exact (g.total h k).trans hn

theorem first (h : G q.V ≡ n [ZMOD 3*q.B]) : ∃ X, q.Point n X := by
  obtain ⟨k,hk⟩ := h.dvd
  refine ⟨q.row 1 0 k,1,0,k,by decide,le_rfl,by ring,?_,rfl⟩
  rw [cubic]
  linear_combination -hk

theorem move (g : q.OK) (rp : 0<r) (sn : 0 ≤ s) (hr : r^2-q.D*s^2=1)
    {M : ℤ} (ne : M≠0) (H : ℤ) :
    ∃ r' s' : ℤ, 0<r' ∧ 0<s' ∧ H<s' ∧ r'^2-q.D*s'^2=1 ∧
      r ≡ r' [ZMOD M] ∧ s ≡ s' [ZMOD M] := by
  obtain ⟨x,y,e,hy,y0,xy,hx,dy⟩ :=
    CubicGapPell.large_solution g.pos g.ns (abs_pos.mpr ne) H
  rw [abs_dvd] at hx dy
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := dy
  have x0 := y0.trans xy
  have dp := g.pos
  refine ⟨r*x+q.D*s*y,r*y+s*x,by positivity,by positivity,?_,?_,
    Int.modEq_iff_dvd.mpr ⟨r*a+q.D*s*b,?_⟩,Int.modEq_iff_dvd.mpr ⟨r*b+s*a,?_⟩⟩
  · exact hy.trans_le ((le_mul_of_one_le_left y0.le (by omega : 1≤r)).trans
      (le_add_of_nonneg_right (mul_nonneg sn x0.le)))
  · linear_combination (x^2-q.D*y^2)*hr+e
  · linear_combination r*ha+q.D*s*hb
  · linear_combination r*hb+s*ha

theorem OK.extend (g : q.OK) (p : q.Point n X) (lp : 0<L) (H : ℤ) :
    ∃ Y, q.Point n Y ∧ Short H Y ∧ Agree L X Y := by
  obtain ⟨r,s,k,rp,sn,hr,hn,rfl⟩ := p
  have nz : 3*q.B*L≠0 := mul_ne_zero (mul_ne_zero (by decide) g.nz) lp.ne'
  obtain ⟨u,v,up,vp,vbig,hp,hu,hv⟩ := move g rp sn hr nz (q.bound n H)
  obtain ⟨d,hd⟩ := (combined q.V q.U hu hv).lift.dvd
  let k' := k-L*d
  have new : G (comb u v q.V q.U)+3*q.B*k'=n := by
    unfold k'
    linear_combination hn+hd
  have ds : L∣3*q.B*L := dvd_mul_left _ _
  refine ⟨q.row u v k',⟨u,v,k',up,vp.le,hp,new,rfl⟩,g.short up vp hp new vbig,?_⟩
  apply translate q.W (combined q.V q.U (hu.of_dvd ds) (hv.of_dvd ds))
  exact Int.modEq_iff_dvd.mpr ⟨-d,by unfold k';ring⟩

#print axioms OK.level
#print axioms OK.extend
end Seed
end ThreeCubesResearch.CubicReturn.Taxicab
