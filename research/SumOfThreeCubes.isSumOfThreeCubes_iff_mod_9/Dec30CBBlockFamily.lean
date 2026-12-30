import Dec30NXSixGrid

/-! Even products from one infinite set are norm returns for all the chosen discriminants. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Block

section Split

variable {p : ℕ} {D M : ℤ}

def Stream (L : ℤ) := {q : ℕ | q.Prime ∧ L∣(q:ℤ)+1}

theorem stream (l : M≠0) : (Stream M).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨q,t,k,h⟩ := Nat.forall_exists_prime_gt_and_zmodEq n
    (show M.natAbs≠0 by omega) (a:=-1) ⟨-1,0,by ring⟩
  exact ⟨q,⟨k,Int.natAbs_dvd.mp (by simpa using Int.modEq_iff_dvd.mp h.symm)⟩,t⟩

theorem split_jacobi (r : p%8=7) (d : ℕ) (l : d≠0) (e : (d:ℤ)∣p+1) :
    jacobiSym d p=1 := by
  have b : Odd p := Nat.odd_iff.mpr (by omega)
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases k : d%2=0
    · obtain ⟨t,g⟩ : ∃ t, d=2*t := ⟨d/2,by omega⟩
      have j := ih t (by omega) (by omega) (dvd_trans ⟨2,by rw [g];push_cast;ring⟩ e)
      rw [g,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,j,jacobiSym.at_two b,
        ZMod.χ₈_nat_mod_eight,r]
      decide
    have a : Odd d := Nat.odd_iff.mpr (by omega)
    have z : (p:ℤ)≡ -1 [ZMOD d] := Int.ModEq.symm (Int.modEq_of_dvd (by simpa using e))
    have i : jacobiSym p d=jacobiSym (-1) d := by
      rw [jacobiSym.mod_left,jacobiSym.mod_left (-1),show (p:ℤ)%d=(-1:ℤ)%d from z]
    rw [jacobiSym.quadratic_reciprocity_if (by omega) (by omega) |>.symm,i,
      jacobiSym.at_neg_one a]
    rcases show d%4=1 ∨ d%4=3 by omega with u|u
    · simp [u,ZMod.χ₄_nat_one_mod_four u]
    rw [ZMod.χ₄_nat_three_mod_four u,if_pos ⟨u,by omega⟩]
    decide

theorem split (h : p.Prime) (d : 0<D) (r : p%8=7) (v : D∣(p:ℤ)+1) :
    ∃ a : ZMod p, (D:ZMod p)=a*a := by
  have : Fact p.Prime := ⟨h⟩
  apply ZMod.isSquare_of_jacobiSym_eq_one
  rw [←Int.natAbs_of_nonneg d.le]
  exact split_jacobi r _ (by omega) (Int.natAbs_dvd.mpr v)

#print axioms stream
#print axioms split

end Split

section Small

variable {p : ℕ} {D M : ℤ}

def RealDisc (D : ℤ) : Prop :=
  0<D ∧ ∀ x y : ℤ, x^2=D*y^2 → x=0 ∧ y=0

theorem box (h : p.Prime) (a : ZMod p) (r : (D:ZMod p)=a*a) :
    ∃ x y : ℤ, (x≠0 ∨ y≠0) ∧ x^2≤p ∧ y^2≤p ∧ (p:ℤ)∣x^2-D*y^2 := by
  have : NeZero p := ⟨h.ne_zero⟩
  let I := Fin (p.sqrt+1)
  let f : I × I → ZMod p := fun t => t.1.val-a*t.2.val
  obtain ⟨⟨i,j⟩,⟨k,l⟩,n,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [ZMod.card,Fintype.card_prod,Fintype.card_fin];exact Nat.lt_succ_sqrt p)
  let x : ℤ := i.val-k.val
  let y : ℤ := j.val-l.val
  have q (u v : I) : ((u.val:ℤ)-v.val)^2≤(p:ℤ) := by
    have i : (u.val:ℤ)≤p.sqrt := by have := u.isLt;omega
    have j : (v.val:ℤ)≤p.sqrt := by have := v.isLt;omega
    have m : ((u.val:ℤ)-v.val)^2≤(p.sqrt:ℤ)*(p.sqrt:ℤ) := by
      nlinarith [mul_nonneg (by omega : 0≤(p.sqrt:ℤ)-u.val+v.val)
        (by omega : 0≤(p.sqrt:ℤ)+u.val-v.val)]
    exact m.trans (by exact_mod_cast Nat.sqrt_le p)
  refine ⟨x,y,?_,q i k,q j l,?_⟩
  · by_contra! z
    unfold x y at z
    have g : i=k := Fin.ext (by omega)
    have b : j=l := Fin.ext (by omega)
    exact n (Prod.ext g b)
  have m : (x:ZMod p)=a*y := by
    change (i.val:ZMod p)-a*j.val=k.val-a*l.val at e
    unfold x y
    push_cast
    linear_combination e
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [r,m]
  ring

theorem small (h : p.Prime) (d : RealDisc D) (r : p%8=7) (v : D∣(p:ℤ)+1) :
    ∃ k x y : ℤ, k≠0 ∧ -D≤k ∧ k≤D ∧ x^2-D*y^2=k*p := by
  obtain ⟨a,b⟩ := split h d.1 r v
  obtain ⟨x,y,n,u,m,k,i⟩ := box h a b
  have q : 0 < (p:ℤ) := by exact_mod_cast h.pos
  refine ⟨k,x,y,?_,?_,?_,by rw [i,mul_comm]⟩
  · rintro rfl
    have t := d.2 x y (by linarith only [i])
    exact n.elim (fun g => g t.1) (fun g => g t.2)
  · apply le_of_mul_le_mul_right _ q
    nlinarith [mul_le_mul_of_nonneg_left m d.1.le,sq_nonneg x]
  apply le_of_mul_le_mul_right _ q
  nlinarith [mul_nonneg d.1.le (sq_nonneg y),mul_le_mul_of_nonneg_right
    (show 1≤D from d.1) q.le]

#print axioms box
#print axioms small

end Small

section Pair

def Return (D M t : ℤ) : Prop :=
  ∃ x y : ℤ, x^2-D*y^2=t ∧ M∣x-1 ∧ M∣y

variable {D M p q x y s t k : ℤ}

theorem one (D M : ℤ) : Return D M 1 :=
  ⟨1,0,by ring,by simp,dvd_zero _⟩

theorem Return.mul (i : Return D M p) (j : Return D M q) : Return D M (p*q) := by
  obtain ⟨u,v,r,⟨a,b⟩,e,f⟩ := i
  obtain ⟨z,w,h,⟨g,m⟩,l,n⟩ := j
  refine ⟨u*z+D*v*w,v*z+u*w,?_,⟨a*z+g+D*e*w,?_⟩,⟨e*z+u*l,?_⟩⟩
  · linear_combination (z^2-D*w^2)*r+p*h
  · linear_combination z*b+m+D*w*f
  linear_combination z*f+u*n

theorem pair (h : k≠0) (f : x^2-D*y^2=k*p) (g : s^2-D*t^2=k*q)
    (i : k*M∣x-s) (j : k*M∣y-t) (l : M∣q+1) : Return D M (p*q) := by
  obtain ⟨a,v⟩ := i
  obtain ⟨b,u⟩ := j
  obtain ⟨c,w⟩ := l
  let X := -q-M*(a*s-D*b*t)
  let Y := -M*(b*s-a*t)
  have z : -k*X=x*s-D*y*t := by
    unfold X
    linear_combination -g-s*v+D*t*u
  have r : -k*Y=y*s-x*t := by
    unfold Y
    linear_combination -s*u+t*v
  refine ⟨X,Y,?_,⟨-c-a*s+D*b*t,?_⟩,⟨a*t-b*s,?_⟩⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 h)
    linear_combination (-k*X+x*s-D*y*t)*z-D*(-k*Y+y*s-x*t)*r+
      (s^2-D*t^2)*f+k*p*g
  · unfold X;linear_combination -w
  unfold Y;ring

#print axioms pair
#print axioms Return.mul

theorem thin {T : Set ℕ} (h : T.Infinite) {β : Type} [Finite β] (F : T → β) :
    ∃ U : Set ℕ, U⊆T ∧ U.Infinite ∧ ∀ p q : T, p.val∈U → q.val∈U → F p=F q := by
  have : Infinite T := Set.infinite_coe_iff.mpr h
  obtain ⟨b,i⟩ := Finite.exists_infinite_fiber F
  let V := F ⁻¹' {b}
  have j : V.Infinite := Set.infinite_coe_iff.mp i
  refine ⟨Subtype.val '' V,?_,j.image Subtype.val_injective.injOn,?_⟩
  · rintro _ ⟨u,_,rfl⟩
    exact u.property
  rintro u v ⟨a,ha,ea⟩ ⟨z,hz,ez⟩
  obtain rfl : a=u := Subtype.ext ea
  obtain rfl : z=v := Subtype.ext ez
  exact (show F a=b from ha).trans (show F z=b from hz).symm

#print axioms thin

end Pair

section Palette

variable {D M : ℤ} {T : Set ℕ}

def Pairs (D M : ℤ) (T : Set ℕ) : Prop :=
  ∀ p∈T, ∀ q∈T, Return D M ((p:ℤ)*q)

theorem palette (d : RealDisc D) (m : M≠0) (v : T.Infinite)
    (i : ∀ p∈T, p.Prime ∧ p%8=7 ∧ D∣(p:ℤ)+1 ∧ M∣(p:ℤ)+1) :
    ∃ U : Set ℕ, U⊆T ∧ U.Infinite ∧ Pairs D M U := by
  have e (p : T) : ∃ k x y : ℤ, k≠0 ∧ -D≤k ∧ k≤D ∧ x^2-D*y^2=k*p.val := by
    obtain ⟨a,b,c,-⟩ := i _ p.property
    exact small a d b c
  choose k x y t using e
  let F : T → Set.Icc (-D) D := fun p => ⟨k p,(t p).2.1,(t p).2.2.1⟩
  have : Finite (Set.Icc (-D) D) := Set.finite_coe_iff.mpr (Set.finite_Icc _ _)
  obtain ⟨V,s,j,c⟩ := thin v F
  obtain ⟨p,b⟩ := j.nonempty
  let r : T := ⟨p,s b⟩
  let a := k r
  have g : a≠0 := (t r).1
  let E : V → T := fun q => ⟨q.val,s q.property⟩
  have l (q : V) : k (E q)=a := congrArg Subtype.val (c (E q) r q.property b)
  have l' (q : V) : (x (E q))^2-D*(y (E q))^2=a*q.val := by
    rw [←l q]
    exact (t (E q)).2.2.2
  let R := ZMod (a*M).natAbs
  have : NeZero (a*M).natAbs := ⟨by simpa using mul_ne_zero g m⟩
  let G : V → R × R := fun q => (x (E q),y (E q))
  obtain ⟨U,h,u,z⟩ := thin j G
  refine ⟨U,h.trans s,u,?_⟩
  intro p hp q hq
  let P : V := ⟨p,h hp⟩
  let Q : V := ⟨q,h hq⟩
  have k' := z P Q hp hq
  apply pair g (l' P) (l' Q) _ _ (i _ (s (h hq))).2.2.2
  · exact Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst k'.symm)))
  exact Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd k'.symm)))

#print axioms palette

end Palette

section Family

variable {D M : ℤ} {T : Set ℕ} {ι : Type*}

theorem Pairs.even (h : Pairs D M T) (S : Finset ℕ) (u : ↑S⊆T) (e : Even S.card) :
    Return D M (↑(∏ p∈S,p)) := by
  suffices (Even S.card → Return D M (↑(∏ p∈S,p))) ∧
      (¬Even S.card → ∀ q∈T, Return D M ((q:ℤ)*↑(∏ p∈S,p))) from this.1 e
  clear e
  induction S using Finset.induction_on with
  | empty => simp [one]
  | @insert p S hp ih =>
    have a : p∈T := u (by simp)
    have b : ↑S⊆T := fun q hq => u (by simp [show q∈S from hq])
    rw [Finset.card_insert_of_notMem hp,Nat.even_add_one,not_not,Finset.prod_insert hp,
      Nat.cast_mul]
    constructor
    · exact fun z => (ih b).2 z p a
    intro z q i
    rw [←mul_assoc]
    exact (h q i p a).mul ((ih b).1 z)

theorem common (D : ι → ℤ) (s : Finset ι)
    (d : ∀ j∈s, RealDisc (D j)) (m : M≠0) (v : T.Infinite)
    (i : ∀ p∈T, p.Prime ∧ p%8=7 ∧ M∣(p:ℤ)+1 ∧ ∀ j∈s, D j∣(p:ℤ)+1) :
    ∃ U : Set ℕ, U⊆T ∧ U.Infinite ∧ ∀ j∈s, Pairs (D j) M U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨T,Set.Subset.rfl,v,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨V,h,t,f⟩ := ih (fun j l => d _ (Finset.mem_insert_of_mem l))
      (fun p l => ⟨(i p l).1,(i p l).2.1,(i p l).2.2.1,
        fun j w => (i p l).2.2.2 _ (Finset.mem_insert_of_mem w)⟩)
    obtain ⟨U,k,b,q⟩ := palette (d a (by simp)) m t
      (fun p l => ⟨(i p (h l)).1,(i p (h l)).2.1,(i p (h l)).2.2.2 a (by simp),
        (i p (h l)).2.2.1⟩)
    refine ⟨U,k.trans h,b,?_⟩
    intro j l
    rcases Finset.mem_insert.mp l with rfl|w
    · exact q
    exact fun x hx y hy => f j w x (k hx) y (k hy)

theorem family (D : ι → ℤ) (s : Finset ι)
    (d : ∀ j∈s, RealDisc (D j)) (m : M≠0) :
    ∃ T : Set ℕ, T.Infinite ∧ T⊆Stream M ∧
      ∀ S : Finset ℕ, ↑S⊆T → Even S.card →
      ∀ j∈s, Return (D j) M (↑(∏ p∈S,p)) := by
  let L := 8*M*∏ j∈s,D j
  have n : L≠0 := mul_ne_zero (mul_ne_zero (by decide) m)
    (Finset.prod_ne_zero_iff.mpr fun j h => (d j h).1.ne')
  have i (p) (h : p∈Stream L) :
      p.Prime ∧ p%8=7 ∧ M∣(p:ℤ)+1 ∧ ∀ j∈s, D j∣(p:ℤ)+1 := by
    have a : 8∣(p:ℤ)+1 := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h.2
    exact ⟨h.1,by omega,dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h.2,
      fun j l => dvd_trans (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem D l) _) h.2⟩
  obtain ⟨T,u,w,j⟩ := common D s d m (stream n) i
  exact ⟨T,w,fun p h => ⟨(i _ (u h)).1,(i _ (u h)).2.2.1⟩,
    fun S l e k h => (j k h).even S l e⟩

#print axioms Pairs.even
#print axioms family

end Family

end Block

end ThreeCubesResearch.Bridge
