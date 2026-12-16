import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 30
Title "単射で符号化した集合を復元できる"

Introduction "単射なら符号 i S から元の集合 S が復元できます。Classical.choose は原像の存在証明から証人を選びます。"

/-- 単射で符号化した集合を復元できる。 -/
Statement {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  Hint "古典的な条件分岐を扱います。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint (strict := true) "i S の原像として S 自身を選べます。"
  Hint (hidden := true) "入力例：`have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩`。変数名は画面に合わせてください。"
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  Hint "復号写像の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.cantorDecode`。変数名は画面に合わせてください。"
  unfold TextII.cantorDecode
  Hint "原像が存在する側の分岐を使います。"
  Hint (hidden := true) "入力例：`rw [dif_pos hex]`。変数名は画面に合わせてください。"
  rw [dif_pos hex]
  Hint "単射性を使って、集合の等号を符号の等号に帰着させます。"
  Hint (hidden := true) "入力例：`apply hi`。変数名は画面に合わせてください。"
  apply hi
  Hint "選択された原像は条件を満たします。"
  Hint (hidden := true) "入力例：`exact Classical.choose_spec hex`。変数名は画面に合わせてください。"
  exact Classical.choose_spec hex


Conclusion "単射で符号化した集合を復元できるを確認しました。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 古典的な条件分岐を扱います。 Lean：`classical`\n2. 後で利用する中間結果を証明する。 i S の原像として S 自身を選べます。 Lean：`have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩`\n3. 定義を展開する。 復号写像の定義を展開します。 Lean：`unfold TextII.cantorDecode`\n4. 等式または同値を用いて書き換える。 原像が存在する側の分岐を使います。 Lean：`rw [dif_pos hex]`\n5. 結論を導く定理の前提を新たな目標とする。 単射性を使って、集合の等号を符号の等号に帰着させます。 Lean：`apply hi`\n6. 得られた証明を現在の結論に適用する。 選択された原像は条件を満たします。 Lean：`exact Classical.choose_spec hex`"
