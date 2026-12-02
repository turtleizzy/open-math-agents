import SquarefreeCubicPositive

/-! Positive rough squarefree cubic values with both parameter residues specified. -/
namespace ThreeCubesResearch.PositiveSquarefreeClass
open PrimeDenominatorForms SquarefreeCubicParameters

/-- A rough-value sieve on each pair of unit-compatible parameter residues. -/
def GridValues (kind : ℕ → Prop) : Prop :=
  ∀ a b c d : ℤ, a≠0 → IsCoprime a d → Irreducible (polynomial a b c d) →
  ∀ N U V : ℕ, U<N → V<N → IsCoprime (N:ℤ) (form a b c d U V) → ∀ L : ℕ,
  ∃ u v : ℕ, L<u ∧ u≡U [MOD N] ∧ v≡V [MOD N] ∧ u.Coprime v ∧
    kind (form a b c d u v).natAbs ∧
    ∀ p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣form a b c d u v

private theorem square_grid : GridValues Squarefree := by
  intro a b c d ha hc irr Q U V uQ _ unit L
  obtain ⟨u,v,large,_,_,_,ru,rv,copr,_,sq,rough⟩ :=
    SquarefreeCubicCongruences.in_progression a b c d ha hc irr (by omega : 0<Q) U V unit L
  exact ⟨u,v,large,ru,rv,copr,sq,rough⟩

private theorem positive (kind : ℕ → Prop) (grid : GridValues kind) {a b c d : ℤ} (ha : 0<a) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (Q : ℕ) (pos : 0<Q) (s t : ℤ)
    (unit : IsCoprime (Q:ℤ) (form a b c d s t)) (L : ℕ) :
    ∃ x y : ℤ, (x:ZMod Q)=s ∧ (y:ZMod Q)=t ∧ IsCoprime x y ∧
      (L:ℤ)<form a b c d x y ∧ kind (form a b c d x y).natAbs ∧
      ∀ p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣form a b c d x y := by
  let : NeZero Q := ⟨pos.ne'⟩
  obtain ⟨m,B,C,D,hB,hC,hD,hcop,ident⟩ := SquarefreeCubicPositive.positive_shear ha hc
  have hi := irred_of_nonzero (a:=a) (b:=B) (c:=C) (d:=D) ha.ne' fun x y hy =>
    (ident x y).symm ▸ integer_value_ne_zero ha.ne' irr (x+m*y) y hy
  let S := ((s:ZMod Q) - m*t).val
  let T := (t:ZMod Q).val
  have hS : (S:ZMod Q)=(s:ZMod Q)-m*t := ZMod.natCast_zmod_val _
  have hT : (T:ZMod Q)=t := ZMod.natCast_zmod_val _
  have hs : ((form a B C D S T:ℤ):ZMod Q)=(form a b c d s t:ℤ) := by
    rw [ident]; simp [form,hS,hT]
  have us : IsCoprime (Q:ℤ) (form a B C D S T) := by
    apply (ZMod.coe_int_isUnit_iff_isCoprime ..).mp
    rw [hs]; exact (ZMod.coe_int_isUnit_iff_isCoprime ..).mpr unit
  obtain ⟨u,v,large,ru,rv,copr,sq,rough⟩ :=
    grid a B C D ha.ne' hcop hi Q S T (ZMod.val_lt _) (ZMod.val_lt _) us L
  have um := (ZMod.natCast_eq_natCast_iff u S Q).mpr ru
  have vm := (ZMod.natCast_eq_natCast_iff v T Q).mpr rv
  obtain ⟨j,k,hjk⟩ := (Nat.isCoprime_iff_coprime.mpr copr : IsCoprime (u:ℤ) (v:ℤ))
  have cp : IsCoprime ((u:ℤ)+m*v) (v:ℤ) := ⟨j,k-j*m,by linear_combination hjk⟩
  have u1 : (1:ℤ)≤u := by exact_mod_cast (show 1≤u by omega)
  have cube := le_self_pow₀ u1 (by decide : 3≠0)
  have ac := le_mul_of_one_le_left (by positivity : (0:ℤ)≤(u:ℤ)^3) (by omega : 1≤a)
  have low : (L:ℤ)<form a B C D u v := by
    dsimp [form]
    have lu : (L:ℤ)<u := by exact_mod_cast large
    linarith [show (0:ℤ)≤B*(u:ℤ)^2*v by positivity,show (0:ℤ)≤C*u*(v:ℤ)^2 by positivity,
      show (0:ℤ)≤D*(v:ℤ)^3 by positivity]
  exact ⟨(u:ℤ)+m*v,v,by simp [um,vm,hS,hT],by simpa using vm.trans hT,cp,
    ident u v ▸ low,ident u v ▸ sq,fun p hp hL => ident u v ▸ rough p hp hL⟩

theorem from_grid (kind : ℕ → Prop) (grid : GridValues kind) {a b c d : ℤ} (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (Q : ℕ) (pos : 0<Q) (s t : ℤ)
    (unit : IsCoprime (Q:ℤ) (form a b c d s t)) (L : ℕ) :
    ∃ x y : ℤ, (x:ZMod Q)=s ∧ (y:ZMod Q)=t ∧ IsCoprime x y ∧
      (L:ℤ)<form a b c d x y ∧ kind (form a b c d x y).natAbs ∧
      ∀ p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣form a b c d x y := by
  rcases lt_or_gt_of_ne ha with neg|posA
  · have flip (x y : ℤ) : form (-a) b (-c) d x y=form a b c d (-x) y := by unfold form; ring
    have cl (x y : ℤ) (h : IsCoprime x y) : IsCoprime (-x) y := by
      obtain ⟨j,k,eq⟩ := h; exact ⟨-j,k,by linear_combination eq⟩
    have negA : 0 < -a := by omega
    have irr' := irred_of_nonzero (a:=-a) (b:=b) (c:=-c) (d:=d) negA.ne' fun x y hy =>
      (flip x y).symm ▸ integer_value_ne_zero ha irr (-x) y hy
    have u' : IsCoprime (Q:ℤ) (form (-a) b (-c) d (-s) t) := by simpa [flip] using unit
    obtain ⟨x,y,xr,yr,cp,lo,sq,rough⟩ := positive kind grid negA (cl _ _ hc) irr' Q pos (-s) t u' L
    exact ⟨-x,y,by simp [xr],yr,cl _ _ cp,flip x y ▸ lo,flip x y ▸ sq,
      fun p hp hL => flip x y ▸ rough p hp hL⟩
  · exact positive kind grid posA hc irr Q pos s t unit L

theorem in_class {a b c d : ℤ} (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (Q : ℕ) (pos : 0<Q) (s t : ℤ)
    (unit : IsCoprime (Q:ℤ) (form a b c d s t)) (L : ℕ) :
    ∃ x y : ℤ, (x:ZMod Q)=s ∧ (y:ZMod Q)=t ∧ IsCoprime x y ∧
      (L:ℤ)<form a b c d x y ∧ Squarefree (form a b c d x y).natAbs ∧
      ∀ p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣form a b c d x y :=
  from_grid Squarefree square_grid ha hc irr Q pos s t unit L

#print axioms in_class
end ThreeCubesResearch.PositiveSquarefreeClass
