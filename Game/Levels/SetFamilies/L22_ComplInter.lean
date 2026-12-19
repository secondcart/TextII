import Game.Topics.SetFamilies

World "SetFamilies"
Level 22
Title "無限個のDe Morgan：共通部分の補集合"

Introduction "
集合族の共通部分の補集合についての De Morgan の法則です。全称量化の否定から反例の存在を得ます。第4回で証明した `TextII.notAll` を書き換えに使います。一般の全称量化の否定から反例を得る方向は古典論理に依存します。
"

/-- 無限個のDe Morgan：共通部分の補集合。 -/
Statement {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  Hint "二つの集合への所属を、同じ元で比較します。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "共通部分の補集合に入ることを、共通部分への所属の否定に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_compl_iff]`"
  rw [Set.mem_compl_iff]
  Hint "共通部分は全称、和集合は存在です。左に全称の否定が現れます。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iInter, Set.mem_iUnion]`"
  rw [Set.mem_iInter, Set.mem_iUnion]
  Hint "第4回で示した全称命題の否定の同値を用いて、左辺を反例の存在に書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.notAll]`"
  rw [TextII.notAll]
  Hint "右辺の補集合への所属と左辺の非所属は定義上同じ条件です。残った同値を閉じましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.complIUnion

Conclusion "
### 証明を振り返る
共通部分から外れるとは、少なくとも一つ、元を含まない集合があるということです。その添字で補集合に入るので、各補集合の和集合が得られます。順方向では `TextII.notAll` を通じて排中律を使います。逆方向は反例を与えられているため排中律は不要です。書き換え後は補集合への所属と非所属が定義上同じなので `rfl` で閉じます。
"
