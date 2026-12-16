import Game.Topics.OrderRelations

World "OrderRelations"
Level 8
Title "最小元の一意性"

Introduction "最大元の証明の向きを反対にします。"

/-- 最小元の一意性。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  Hint (strict := true) "最小元 m は集合の元 n 以下です。"
  Hint (hidden := true) "入力例：`have hmn : R m n := hm.2 n hn.1`。変数名は画面に合わせてください。"
  have hmn : R m n := hm.2 n hn.1
  Hint (strict := true) "最小元 n は m 以下です。"
  Hint (hidden := true) "入力例：`have hnm : R n m := hn.2 m hm.1`。変数名は画面に合わせてください。"
  have hnm : R n m := hn.2 m hm.1
  Hint "双方向の関係から等号を得ます。"
  Hint (hidden := true) "入力例：`exact hR.2.1 m n hmn hnm`。変数名は画面に合わせてください。"
  exact hR.2.1 m n hmn hnm

NewDefinition TextII.LeastIn
NewTheorem TextII.greatestUnique

Conclusion "最小元も存在すれば一意です。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 最小元 m は集合の元 n 以下です。 Lean：`have hmn : R m n := hm.2 n hn.1`\n2. 後で利用する中間結果を証明する。 最小元 n は m 以下です。 Lean：`have hnm : R n m := hn.2 m hm.1`\n3. 得られた証明を現在の結論に適用する。 双方向の関係から等号を得ます。 Lean：`exact hR.2.1 m n hmn hnm`"
