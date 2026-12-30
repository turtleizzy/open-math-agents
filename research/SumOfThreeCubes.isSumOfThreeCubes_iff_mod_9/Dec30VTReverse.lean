import Dec30VTRun

/-! Rebase at any point and run the same conic backwards. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid

set_option maxHeartbeats 1800000

variable {n : ℤ} {P : Test} (s : Seed n P)

theorem precision (j : ℕ) :
    s.K ∣ (point s j).a-s.a ∧ s.K ∣ (point s j).b-s.b ∧
    s.K ∣ (point s j).c-s.c ∧ s.K ∣ (point s j).d-s.d := by
  let g := point s j
  obtain ⟨_,⟨x,hx⟩,⟨y,hy⟩⟩ := s.orbit j
  rw [←g.x] at hx
  rw [←g.y] at hy
  unfold X Seed.modulus at hx
  unfold Y Seed.modulus at hy
  have c : g.c-s.c=s.K*(2*n*s.v*x) := by
    apply mul_left_cancel₀ s.signs.1.ne'
    linear_combination hx
  have d : g.d-s.d=s.K*(2*n*s.u*x) := by
    apply mul_left_cancel₀ s.pos.ne'
    have u : s.v*g.d=s.u*g.c := frame s j
    linear_combination u-s.frame+s.u*c
  have b : g.a-g.b-(s.a-s.b)=s.K*(2*n*ell s.u s.v*y) := by
    apply mul_left_cancel₀ s.pos.ne'
    linear_combination hy
  have l : g.a+g.b+g.c=n := g.mixed.row.level
  have r := s.start.row.level
  change s.K∣g.a-s.a ∧ s.K∣g.b-s.b ∧ s.K∣g.c-s.c ∧ s.K∣g.d-s.d
  refine ⟨⟨n*(ell s.u s.v*y-s.v*x),?_⟩,⟨-n*(ell s.u s.v*y+s.v*x),?_⟩,⟨_,c⟩,⟨_,d⟩⟩
  · apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination l-r-c+b
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination l-r-c-b

private theorem chain {a b c K : ℤ} (i : K∣a-b) (j : K∣b-c) : K∣a-c := by
  simpa only [sub_add_sub_cancel] using dvd_add i j

noncomputable def back (j : ℕ) : Seed n P where
  a := (point s j).a
  b := (point s j).b
  c := (point s j).c
  d := (point s j).d
  u := s.u
  v := s.v
  K := s.K
  U := s.U
  V := -s.V
  nz := s.nz
  start := (point s j).mixed
  neg := s.neg
  pos := s.pos
  frame := frame s j
  kn := s.kn
  stay := by
    intro A B C D a b c d
    obtain ⟨x,y,z,w⟩ := precision s j
    exact s.stay _ _ _ _ (chain a x) (chain b y) (chain c z) (chain d w)
  norm := by rw [neg_sq];exact s.norm
  hU := s.hU
  hV := dvd_neg.mpr s.hV
  vn := neg_ne_zero.mpr s.vn

theorem back_walk (j i l : ℕ) (d : j=i+l) : (back s j).walk i=s.walk l := by
  induction i generalizing l with
  | zero =>
    rw [zero_add] at d
    subst j
    exact Prod.ext (point s l).x (point s l).y
  | succ i ih =>
    have t := ih (l+1) (by omega)
    rw [Seed.walk,t,Seed.walk]
    change (s.U*(s.U*(s.walk l).1+discr s.u s.v*s.V*(s.walk l).2)+
        discr s.u s.v*(-s.V)*(s.V*(s.walk l).1+s.U*(s.walk l).2),
      -s.V*(s.U*(s.walk l).1+discr s.u s.v*s.V*(s.walk l).2)+
        s.U*(s.V*(s.walk l).1+s.U*(s.walk l).2))=s.walk l
    apply Prod.ext
    · dsimp
      linear_combination (s.walk l).1*s.norm
    dsimp
    linear_combination (s.walk l).2*s.norm

theorem back_clear (j i l : ℕ) (d : j=i+l) : Clear (back s j) i ↔ Clear s l := by
  let g := point (back s j) i
  have x := g.x
  have y := g.y
  rw [back_walk s j i l d] at x y
  obtain ⟨a,b,_⟩ := unique s (j:=l) g.mixed.row.level x y
  change Trivial g.a g.b ↔ Trivial _ _
  rw [a,b]

#print axioms back_clear

end ThreeCubesResearch.VT.Index
