import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 44
Title "有限型：濃度の大小と要素数の大小"

Introduction "有限型では濃度の大小は要素数の大小と一致します。"

/-- 有限型：濃度の大小と要素数の大小。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "単射の存在を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨f⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨f⟩
  Hint "第17回で利用した要素数比較の定理を使います。"
  Hint (hidden := true) "入力例：`exact Fintype.card_le_of_injective f f.injective`。変数名は画面に合わせてください。"
  exact Fintype.card_le_of_injective f f.injective
  Hint "要素数の大小を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "前問の番号の包含写像を利用した定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.cardLEToSize h`。変数名は画面に合わせてください。"
  exact TextII.cardLEToSize h

NewTheorem TextII.cardLEToSize

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 単射の存在を仮定します。 Lean：`intro h`\n3. 仮定を分解し、必要な証人や条件を取り出す。 単射を取り出します。 Lean：`rcases h with ⟨f⟩`\n4. 得られた証明を現在の結論に適用する。 第17回で利用した要素数比較の定理を使います。 Lean：`exact Fintype.card_le_of_injective f f.injective`\n5. 仮定を置くか、任意の対象を固定する。 要素数の大小を仮定します。 Lean：`intro h`\n6. 得られた証明を現在の結論に適用する。 前問の番号の包含写像を利用した定理を使います。 Lean：`exact TextII.cardLEToSize h`"
