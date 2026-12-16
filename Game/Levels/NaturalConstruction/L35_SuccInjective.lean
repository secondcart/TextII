import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 35
Title "Peanoの性質：後者写像は単射"

Introduction "第17回の succInjective は Nat.succ の単射性でした。今回は抽象的な後者の単射性なので setSuccInjective と名付けます。"

/-- Peanoの性質：後者写像は単射。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  Hint "二つの後者が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro x y h`。変数名は画面に合わせてください。"
  intro x y h
  Hint "等号の決定可能性を古典的に用意します。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "x と y が異なると仮定します。"
  Hint (hidden := true) "入力例：`by_contra hn`。変数名は画面に合わせてください。"
  by_contra hn
  Hint (strict := true) "後者の等号から x は y に属します。"
  Hint (hidden := true) "入力例：`have hxy : E x y := TextII.succEqualMem E s hs x y h hn`。変数名は画面に合わせてください。"
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  Hint (strict := true) "逆方向の所属も同じ補題から得ます。"
  Hint (hidden := true) "入力例：`have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)`。変数名は画面に合わせてください。"
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)
  Hint "二元の所属循環は禁止されているので矛盾します。"
  Hint (hidden := true) "入力例：`exact hCycle x y ⟨hxy, hyx⟩`。変数名は画面に合わせてください。"
  exact hCycle x y ⟨hxy, hyx⟩

NewTheorem TextII.succEqualMem

Conclusion "Peanoの性質：後者写像は単射を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの後者が等しいと仮定します。 Lean：`intro x y h`\n2. 古典論理の決定可能性を利用できるようにする。 等号の決定可能性を古典的に用意します。 Lean：`classical`\n3. 結論の否定を仮定して矛盾を導く。 x と y が異なると仮定します。 Lean：`by_contra hn`\n4. 後で利用する中間結果を証明する。 後者の等号から x は y に属します。 Lean：`have hxy : E x y := TextII.succEqualMem E s hs x y h hn`\n5. 後で利用する中間結果を証明する。 逆方向の所属も同じ補題から得ます。 Lean：`have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)`\n6. 得られた証明を現在の結論に適用する。 二元の所属循環は禁止されているので矛盾します。 Lean：`exact hCycle x y ⟨hxy, hyx⟩`"
