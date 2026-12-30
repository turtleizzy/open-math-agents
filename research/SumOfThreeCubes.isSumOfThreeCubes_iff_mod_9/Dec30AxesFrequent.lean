import Dec30AxesRegular

/-! Transport across adjacent good sites gives one fixed law at arbitrarily large smooth moduli. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {P : ℕ}

/-- At unbounded scales one primitive sample follows the same linear law. -/
def Frequent (A : Vec) (T : ℕ → Vec) (E b p ℓ P : ℕ) (L U V : ℤ) :=
  ∀ R : ℕ, ∃ X : ℕ, R≤ X ∧ Smooth p ℓ X ∧ ∃ d : Sample,
    Recorded A (atPower T E b X) E P b X d ∧ L*d.k=d.g*(U*d.x+V*d.y)

theorem frequent (f : Fixed n D A E T) (w : Twin D A E p ℓ) (l : Frozen b D A T)
    (pb : 0< b) (a : 4*(p*ℓ)≤ P)
    (o : ∀ Y : ℕ, P< Y → Smooth p ℓ Y → Den A (atPower T E b Y) (Y^(depth b)) P) :
    ∃ L U V : ℤ, 0< L ∧ Frequent A T E b p ℓ P L U V := by
  obtain ⟨N,reg⟩ := regular f w l pb a o
  obtain ⟨M,k,x,gx,reach⟩ := travel f w l pb (N+2)
  let G := Large A T E b p ℓ M
  let X := scale p ℓ
  have ge (y : Site) : rad y< X y := above w _
  have xp (y : Site) : 0< X y := (Nat.zero_le _).trans_lt (ge y)
  have on (y : Site) (h : G y) : Regular A T E b P (X y) := by
    have := h.1
    exact reg _ (by have := ge y;omega) (scale_smooth _)
  obtain ⟨F,q⟩ := groups (G:=G) (p:=p) (ℓ:=ℓ) (A:=A) (T:=T) (E:=E) (b:=b) (P:=P)
    (fun y hy => (on y hy).points hy.2)
  have overlap (y z : Site) (hy : G y) (hz : G z) (v : Near y z) :
      Overlap (order b) (F y) (F z) := by
    have r := reg _ (large_common w v (k.trans hy.1)) (scale_smooth _)
    have u := span w v.rev
    rw [comm z y] at u
    have j := Nat.mul_pos w.left.prime.pos w.right.prime.pos
    exact edge_overlap pb f (by omega) (by omega) r.size r.den
      (span w v) u (xp y) (xp z) (q y hy).2 (q z hz).2
  have save (K : ℤ) (u : 0≤ K) :
      ∃ y, G y ∧ Linked G x y ∧ ∀ i, K*sizeOut (F y i)< height (F y i)^2 := by
    obtain ⟨y,h,p,c⟩ := reach K.toNat
    have z : K≤(X y:ℤ) := by have := ge y;omega
    exact ⟨y,h,p,fun i => ((q y h).2 i).save pb (on y h).size u z⟩
  obtain ⟨L,U,V,pos,r⟩ := law (G:=G) (F:=F) gx (fun y h => (q y h).1)
    overlap (fun y h i => ((q y h).2 i).primitive) save
  refine ⟨L,U,V,pos,fun R => ?_⟩
  obtain ⟨y,h,p,c⟩ := reach R
  obtain ⟨i,m⟩ := r y h p
  exact ⟨X y,c.trans (ge y).le,scale_smooth y,F y i,(q y h).2 i,m⟩

#print axioms frequent

end ThreeCubesResearch.Axes
