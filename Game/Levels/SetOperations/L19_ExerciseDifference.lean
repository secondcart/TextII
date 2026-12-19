import Game.Topics.SetOperations

World "SetOperations"
Level 19
Title "二度に分けて差集合を取る"

Introduction "
第12問では和集合を除いた集合を二つの差集合の共通部分にしました。今回はまず B を除き、次に C を除く操作をまとめます。所属条件を紙に書き、二つの非所属の条件がどのように並ぶか考えてみましょう。
"

/-- 二度に分けて差集合を取る。 -/
Statement {α : Type*} (A B C : Set α) : (A \ B) \ C = A \ (B ∪ C) := by
  Hint "外延性で、二度除いた集合とまとめて除いた集合への所属を比べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "差集合と和集合を所属条件の連言・否定・選言に直しましょう。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_sdiff, Set.mem_union]`"
  simp only [Set.mem_sdiff, Set.mem_union]
  Hint "右辺の「B または C に属する」の否定を、第2回で学んだ法則で二つの非所属に分けます。"
  Hint (hidden := true) "入力例　`rw [TextII.deMorganOr ({x} ∈ {B}) ({x} ∈ {C})]`"
  rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
  Hint "同じ三条件を組み替える二方向の証明に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "二度差集合を取った左側の所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "最初の差集合への所属と C への非所属を分け、最初の条件も二つに分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨⟨ha, hnb⟩, hnc⟩`"
  rcases h with ⟨⟨ha, hnb⟩, hnc⟩
  Hint "A への所属の後に、二つの非所属を一組にして置きましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{ha}, {hnb}, {hnc}⟩`"
  exact ⟨ha, hnb, hnc⟩
  Hint "逆向きではまとめて除いた右側の条件を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "三つの条件を取り出すと、どれが最初の差集合を表すでしょうか。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨ha, hnb, hnc⟩`"
  rcases h with ⟨ha, hnb, hnc⟩
  Hint "A への所属と B への非所属を先にまとめ、C への非所属を添えます。"
  Hint (hidden := true) "入力例　`exact ⟨⟨{ha}, {hnb}⟩, {hnc}⟩`"
  exact ⟨⟨ha, hnb⟩, hnc⟩

NewTheorem TextII.symDiffEmptyIff TextII.interDistribUnion TextII.unionDistribInter TextII.relativeDeMorganInter

Conclusion "
### 紙の証明
左辺に属するには A に属し、B に属さず、C にも属さないことが必要十分です。右辺への所属は A に属し、B と C の和集合に属さないことです。選言の否定についての De Morgan の法則により、右辺も同じ三条件に帰着します。括弧の付け方を変えるだけで両方向が示せ、排中律は不要です。
"
