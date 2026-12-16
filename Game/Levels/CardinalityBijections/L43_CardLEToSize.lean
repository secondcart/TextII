import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 43
Title "有限型：要素数の大小から濃度の大小"

Introduction "α の番号付け、番号の包含写像、β の番号付けの逆を合成します。"

/-- 有限型：要素数の大小から濃度の大小。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  Hint "三つの写像を合成した写像を選びます。"
  Hint (hidden := true) "入力例：`apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))`。変数名は画面に合わせてください。"
  apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))
  Hint "二つの出力が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "最初の番号付けの単射性を利用します。"
  Hint (hidden := true) "入力例：`apply (Fintype.equivFin α).injective`。変数名は画面に合わせてください。"
  apply (Fintype.equivFin α).injective
  Hint "番号の包含写像の単射性を利用します。"
  Hint (hidden := true) "入力例：`apply TextII.finIncludeInj h`。変数名は画面に合わせてください。"
  apply TextII.finIncludeInj h
  Hint "最後の逆写像の単射性を利用します。"
  Hint (hidden := true) "入力例：`apply (Fintype.equivFin β).symm.injective`。変数名は画面に合わせてください。"
  apply (Fintype.equivFin β).symm.injective
  Hint "合成写像の出力の等号を使います。"
  Hint (hidden := true) "入力例：`exact hab`。変数名は画面に合わせてください。"
  exact hab

NewTheorem TextII.finIncludeInj

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 三つの写像を合成した写像を選びます。 Lean：`apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))`\n2. 仮定を置くか、任意の対象を固定する。 二つの出力が等しいと仮定します。 Lean：`intro a b hab`\n3. 結論を導く定理の前提を新たな目標とする。 最初の番号付けの単射性を利用します。 Lean：`apply (Fintype.equivFin α).injective`\n4. 結論を導く定理の前提を新たな目標とする。 番号の包含写像の単射性を利用します。 Lean：`apply TextII.finIncludeInj h`\n5. 結論を導く定理の前提を新たな目標とする。 最後の逆写像の単射性を利用します。 Lean：`apply (Fintype.equivFin β).symm.injective`\n6. 得られた証明を現在の結論に適用する。 合成写像の出力の等号を使います。 Lean：`exact hab`"
