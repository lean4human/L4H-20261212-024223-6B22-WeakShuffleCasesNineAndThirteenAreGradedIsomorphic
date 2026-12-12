import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (K : Type*) [Field K] [CharZero K],
    let Letter := Fin 3
    let Word := List Letter
    let WordSpace := Word →₀ K
    let firstCoefficient (caseThirteen : Bool) (x y : Letter) : K :=
      if (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) ∨
          (caseThirteen = true ∧ x = 1 ∧ y = 0) then 1 else 0
    let shuffleWords (caseThirteen : Bool) (u v : Word) : WordSpace :=
      Nat.rec (motive := fun _ => Word → Word → WordSpace)
        (fun _ _ => 0)
        (fun _ previous left right =>
          match left, right with
          | [], _ => Finsupp.single right 1
          | _, [] => Finsupp.single left 1
          | a :: leftTail, b :: rightTail =>
            firstCoefficient caseThirteen a b •
                Finsupp.lmapDomain K K (List.cons a) (previous leftTail (b :: rightTail)) +
            firstCoefficient caseThirteen b a •
                Finsupp.lmapDomain K K (List.cons b) (previous (a :: leftTail) rightTail))
        (u.length + v.length + 1) u v
    let product (caseThirteen : Bool) (x y : WordSpace) : WordSpace :=
      x.sum fun u r => y.sum fun v s => (r * s) • shuffleWords caseThirteen u v
    let emptyWord : WordSpace := Finsupp.single ([] : Word) 1
    ∃ φ : WordSpace ≃ₗ[K] WordSpace,
      φ emptyWord = emptyWord ∧
      (∀ x y, φ (product false x y) = product true (φ x) (φ y)) ∧
      ∀ u v : Word, v.length ≠ u.length → φ (Finsupp.single u 1) v = 0
