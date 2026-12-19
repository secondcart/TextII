import Game.Topics.SetOperations

World "SetOperations"
Level 20
Title "二つの De Morgan の法則をつなぐ"

Introduction "
共通部分と和集合が入れ子になった集合を U から除きます。これまでに証明した集合の等式を順に使い、所属条件を毎回展開せずに処理しましょう。まず外側から考えてください。

第12問で説明した優先順位により、右辺が `U \\ A ∪ U \\ B ∩ (U \\ C)` と表示されても、元の括弧付きの式と同じ意味です。
"

/-- 二つの De Morgan の法則をつなぐ。 -/
Statement {α : Type*} (U A B C : Set α) : U \ (A ∩ (B ∪ C)) = (U \ A) ∪ ((U \ B) ∩ (U \ C)) := by
  Hint "まず外側の共通部分を除く式を、第13問の等式で書き換えましょう。どの集合が共通部分の二つの因子ですか。"
  Hint (hidden := true) "入力例　`rw [TextII.relativeDeMorganInter {U} {A} ({B} ∪ {C})]`"
  rw [TextII.relativeDeMorganInter U A (B ∪ C)]
  Hint "残った和集合を除く式を、第12問の等式で書き換えましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.relativeDeMorganUnion {U} {B} {C}]`"
  rw [TextII.relativeDeMorganUnion U B C]

Conclusion "
### 紙の証明
まず共通部分を除く法則により、U から A を除いた集合と、U から B ∪ C を除いた集合との和集合になります。さらに和集合を除く法則を後者に適用すると、右辺が得られます。最初の書き換えの根拠となる第13問の定理が古典論理に依存し、二番目の定理は排中律を使いません。
"
