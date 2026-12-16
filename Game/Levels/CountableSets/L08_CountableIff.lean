import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 8
Title "可算なら有限または可算無限"

Introduction "
可算な型を有限な場合と無限な場合に分けます。無限な場合に自然数との全単射を作るには、可算性に加えてどちら向きの単射が必要でしょうか。
"

/-- 可算なら有限または可算無限。 -/
Statement (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  Hint (strict := true) "同値の二方向を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hc`"
  intro hc
  Hint (strict := true) "可算性を局所型クラスとして利用します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable {α} := {hc}`"
  letI : Countable α := hc
  Hint (strict := true) "有限か無限かで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases finite_or_infinite {α} with hf | hi`"
  rcases finite_or_infinite α with hf | hi
  Hint (strict := true) "有限の場合は左の選言です。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "目標は `Finite {α}` です。有限性は仮定そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hf}`"
  exact hf
  Hint (strict := true) "無限の場合は可算無限性を示します。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "無限性を局所型クラスに登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Infinite {α} := {hi}`"
  letI : Infinite α := hi
  Hint (strict := true) "可算かつ無限の結果を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.countablyInfiniteOfCountable {α}`"
  exact TextII.countablyInfiniteOfCountable α
  Hint (strict := true) "逆方向では選言を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "有限または可算無限に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with hf | hi`"
  rcases h with hf | hi
  Hint (strict := true) "有限性を局所型クラスに登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Finite {α} := {hf}`"
  letI : Finite α := hf
  Hint (strict := true) "有限型は可算であるインスタンスを探します。"
  Hint (hidden := true) (strict := true) "入力例　`infer_instance`"
  infer_instance
  Hint (strict := true) "目標は `Countable {α}` です。可算無限なら可算です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.countablyInfiniteCountable {α} {hi}`"
  exact TextII.countablyInfiniteCountable α hi

NewTheorem finite_or_infinite TextII.countablyInfiniteCountable

Conclusion "
### 紙の証明
可算な型は有限であるか、無限である。無限なら自然数からその型への単射があり、可算性による逆向きの単射と合わせて全単射を得る。逆に有限な型も自然数と全単射を持つ型も可算である。
"
