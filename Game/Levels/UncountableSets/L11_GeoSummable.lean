import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 11
Title "公比 1/3 の等比級数の収束"

Introduction "
三進小数で右へ一桁進むと、同じ桁の寄与は何倍になりますか。

まず、初項 1、公比 1/3 の等比級数を考えます。`Summable` は無限に足したときに和が存在するという条件です。
"

/-- 公比 1/3 の等比級数の収束。 -/
Statement : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  Hint "各項は同じ数 1/3 の自然数乗です。等比級数の収束条件に帰着させます。"
  Hint (hidden := true) "入力例　`apply TextII.geometricConverges`"
  apply TextII.geometricConverges
  Hint "まず公比は正なので 0 以上です。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num
  Hint "次に 1/3 と 1 を比較します。分母を払えば 1 < 3 です。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition Summable
NewTheorem TextII.geometricConverges

Conclusion "
### 紙の証明
公比 1/3 は 0 以上で 1 より小さいので、等比級数は収束します。`apply` で一般則を使うと、確認すべき二つの不等式が現れます。
"
