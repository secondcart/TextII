import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 35
Title "Peanoの性質：後者写像は単射"

Introduction "第17回の succInjective は Nat.succ の単射性でした。今回は抽象的な後者の単射性なので setSuccInjective と名付けます。"

/-- Peanoの性質：後者写像は単射。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  Hint "二つの後者が等しいと仮定します。"
  intro x y h
  Hint "等号の決定可能性を古典的に用意します。"
  classical
  Hint "x と y が異なると仮定します。"
  by_contra hn
  Hint "後者の等号から x は y に属します。"
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  Hint "逆方向の所属も同じ補題から得ます。"
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)
  Hint "二元の所属循環は禁止されているので矛盾します。"
  exact hCycle x y ⟨hxy, hyx⟩

NewTheorem TextII.succEqualMem

Conclusion "Peanoの性質：後者写像は単射を証明できました。"
