import Game.Topics.SetOperations

World "SetOperations"
Level 20
Title "演習7.4の別解：一般の定理を再利用する"

Introduction "前問と同じ命題を、今度は第12問の一般定理から導きます。相対補集合の全体集合 U に何を代入すればよいか考えてください。"

/-- 演習7.4の別解：一般の定理を再利用する。表示された命題を証明してください。 -/
Statement {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact TextII.relativeDeMorganUnion A B C` で U,A,B に今回の A,B,C を代入します。"
  exact TextII.relativeDeMorganUnion A B C

Conclusion "同じ構造を見抜けば、すでに証明した定理を再利用できます。短い証明そのものより、再利用できる理由を理解することが大切です。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Lean：`exact TextII.relativeDeMorganUnion A B C`"
