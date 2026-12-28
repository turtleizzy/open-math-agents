import Dec27GEOrbitTerminal

/-! Recover an arbitrary marked terminal divisor with full congruence
on the good modulus and unit coordinates on the bad modulus. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

variable {s r : State ℤ} {w H : ℤ} {j K L : ℕ}

private theorem recover (hs : s.Valid) (sx : s.x= -1) (sy : s.y= -w)
    (hw : w≠0) (ck : IsCoprime (K:ℤ) (s.a*s.b))
    (h : Finish s r j w H) (ret : reduce K (s.go j)=reduce K s)
    (a : (s.go j).a ≡ s.a [ZMOD (K:ℤ)*w]) (b : (s.go j).b ≡ s.b [ZMOD (K:ℤ)*w]) :
    reduce K r=reduce K s := by
  have ra : (r.go j).a ≡ s.a [ZMOD (K:ℤ)*w] := by rw [h.lastA];exact a
  have rb : (r.go j).b ≡ s.b [ZMOD (K:ℤ)*w] := by rw [h.lastB];exact b
  have l : (r.go j).l ≡ s.l [ZMOD (K:ℤ)] := by
    have f := h.strong.valid.travel j
    unfold Valid at f hs
    rw [h.lastX,h.lastY,show (r.go j).l*(-1)* -w=(r.go j).l*w by ring] at f
    rw [sx,sy,show s.l*(-1)* -w=s.l*w by ring] at hs
    apply Int.ModEq.mul_right_cancel' hw
    rw [f,hs]
    exact ((rb.mul_right ((-1:ℤ)^3)).add_right ((-w)^3)).add (ra.mul rb)
  have u : IsUnit ((reduce K s).a*(reduce K s).b) := by
    dsimp [reduce]
    rw [←Int.cast_mul]
    exact (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr ck
  symm
  apply go_cancel (reduce_valid hs K) (reduce_valid h.strong.valid K) u j
  rw [←reduce_go,←reduce_go]
  have d : (K:ℤ)∣(K:ℤ)*w := dvd_mul_right _ _
  rw [ret]
  symm
  exact State.ext ((ZMod.intCast_eq_intCast_iff ..).mpr (ra.of_dvd d))
    ((ZMod.intCast_eq_intCast_iff ..).mpr (rb.of_dvd d))
    (by simp [reduce,h.lastX,sx]) (by simp [reduce,h.lastY,sy])
    ((ZMod.intCast_eq_intCast_iff ..).mpr l)

private theorem shrink {R : ℕ} (e : reduce R r=reduce R s) (d : (K:ℤ)∣R) :
    reduce K r=reduce K s := by
  have m (x y : ℤ) (f : (x:ZMod R)=y) : (x:ZMod K)=y :=
    (ZMod.intCast_eq_intCast_iff ..).mpr (((ZMod.intCast_eq_intCast_iff ..).mp f).of_dvd d)
  exact State.ext (m _ _ (congrArg a e)) (m _ _ (congrArg b e)) (m _ _ (congrArg x e))
    (m _ _ (congrArg y e)) (m _ _ (congrArg l e))

theorem reach (hs : s.Valid) (sx : s.x= -1) (sy : s.y= -w)
    (ha : 0<s.a) (hb : 4 ≤ s.b) (big : 3*|w| +2<s.b)
    (hw : w≠0) (dw : w∣1-s.a) (K L : ℕ) (hk : 0<K) (hl : 0<L)
    (ck : IsCoprime (K:ℤ) (s.a*s.b)) (cw : IsCoprime w (s.a*s.b))
    (dz : (L:ℤ)∣s.a*s.b) (uz : IsCoprime w (L:ℤ)) (H : ℤ) :
    ∃ (j : ℕ) (r : State ℤ), Finish s r j w H ∧ reduce K r=reduce K s ∧
      r.x ≡ -1 [ZMOD (L:ℤ)] ∧ r.y ≡ -w [ZMOD (L:ℤ)] := by
  let R := ((K:ℤ)*w).natAbs
  let : NeZero R := ⟨Int.natAbs_ne_zero.mpr
    (mul_ne_zero (show (K:ℤ)≠0 by omega) hw)⟩
  let : NeZero L := ⟨hl.ne'⟩
  have cr : IsCoprime (R:ℤ) (s.a*s.b) := by
    exact (ck.mul_left cw).of_isCoprime_of_dvd_left (by unfold R;rw [Int.natCast_natAbs,abs_dvd])
  have u : IsUnit ((reduce R s).a*(reduce R s).b) := by
    dsimp [reduce]
    rw [←Int.cast_mul]
    exact (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr cr
  let g : (ZMod L)ˣ × (ZMod L)ˣ := (-1,ZMod.unitOfIsCoprime (-w) uz.neg_left)
  obtain ⟨k,hk',ret,z⟩ := both g (reduce_valid hs R) u (H.natAbs+1)
  rw [←reduce_go] at ret
  have a := (Int.modEq_natAbs (n:=(K:ℤ)*w)).mp (show (s.go (3*k)).a ≡ s.a [ZMOD (R:ℤ)] from
    (ZMod.intCast_eq_intCast_iff ..).mp (congrArg State.a ret))
  have b := (Int.modEq_natAbs (n:=(K:ℤ)*w)).mp (show (s.go (3*k)).b ≡ s.b [ZMOD (R:ℤ)] from
    (ZMod.intCast_eq_intCast_iff ..).mp (congrArg State.b ret))
  have d := (a.of_dvd (dvd_mul_left w (K:ℤ))).sub_left 1
  obtain ⟨r,h⟩ := pull_terminal ha hb big (show H+2<((3*k:ℕ):ℤ) by omega)
    (by omega) (by omega) (d.dvd_iff.mpr dw)
  have retK := shrink (K:=K) ret
    ((dvd_mul_right (K:ℤ) w).trans Int.dvd_natAbs_self)
  have hz : (reduce L r).a*(reduce L r).b=0 := by
    dsimp [reduce]
    rw [←Int.cast_mul,h.a,h.b]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dz
  have ex := zero_reverse (reduce_valid h.strong.valid L) hz (3*k) g
  rw [z,←reduce_go] at ex
  obtain ⟨x,y⟩ := ex (by simp [reduce,h.lastX,g]) (by simp [reduce,h.lastY,g])
  exact ⟨3*k,r,h,recover hs sx sy hw ck h retK a b,
    (ZMod.intCast_eq_intCast_iff ..).mp (by simpa [reduce,g] using x),
    (ZMod.intCast_eq_intCast_iff ..).mp (by simpa [reduce,g] using y)⟩

#print axioms reach
end ThreeCubesResearch.GURec.State.Shift.Orbit
