import Game.Topics.OrderRelations

World "OrderRelations"
Level 7
Title "最大元の一意性"

Introduction "最大元は集合に属する必要があります。二つ存在したとして反対称性を使います。"

/-- 最大元の一意性。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  Hint (strict := true) "m は集合の元なので最大元 n 以下です。"
  Hint (hidden := true) "入力例：`have hmn : R m n := hn.2 m hm.1`。変数名は画面に合わせてください。"
  have hmn : R m n := hn.2 m hm.1
  Hint (strict := true) "同様に n は m 以下です。"
  Hint (hidden := true) "入力例：`have hnm : R n m := hm.2 n hn.1`。変数名は画面に合わせてください。"
  have hnm : R n m := hm.2 n hn.1
  Hint "半順序の反対称性から等号を得ます。"
  Hint (hidden := true) "入力例：`exact hR.2.1 m n hmn hnm`。変数名は画面に合わせてください。"
  exact hR.2.1 m n hmn hnm

NewDefinition TextII.GreatestIn

Conclusion "存在は保証しませんが、存在すれば一意です。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 m は集合の元なので最大元 n 以下です。 Lean：`have hmn : R m n := hn.2 m hm.1`\n2. 後で利用する中間結果を証明する。 同様に n は m 以下です。 Lean：`have hnm : R n m := hm.2 n hn.1`\n3. 得られた証明を現在の結論に適用する。 半順序の反対称性から等号を得ます。 Lean：`exact hR.2.1 m n hmn hnm`"
