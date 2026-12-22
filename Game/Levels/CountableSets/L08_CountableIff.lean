import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 8
Title "可算なら有限または可算無限"

Introduction "
第2問の有限な例と第6問の無限な場合で、可算な型をすべて説明できるでしょうか。`letI` で、取り出した仮定を Lean の型クラスの推論に使えるようにします。
"

/-- 可算なら有限または可算無限。 -/
Statement (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  Hint "同値の二方向を証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "可算性の仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro hc`"
  intro hc
  Hint (strict := true) "可算性を局所型クラスとして利用します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable {α} := {hc}`"
  letI : Countable α := hc
  Hint (strict := true) "有限か無限かで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases finite_or_infinite {α} with hf | hi`"
  rcases finite_or_infinite α with hf | hi
  Hint "有限の場合は左の選言です。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "目標は `Finite {α}` です。有限性は仮定そのものです。"
  Hint (hidden := true) "入力例　`exact {hf}`"
  exact hf
  Hint "無限の場合は可算無限性を示します。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint (strict := true) "無限性を局所型クラスに登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Infinite {α} := {hi}`"
  letI : Infinite α := hi
  Hint "第6問を使うための二つの型クラスがそろいました。"
  Hint (hidden := true) "入力例　`exact TextII.countablyInfiniteOfCountable {α}`"
  exact TextII.countablyInfiniteOfCountable α
  Hint "逆方向では選言を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "有限または可算無限に分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with hf | hi`"
  rcases h with hf | hi
  Hint (strict := true) "有限性を局所型クラスに登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Finite {α} := {hf}`"
  letI : Finite α := hf
  Hint "有限型は可算であるインスタンスを探します。"
  Hint (hidden := true) "入力例　`infer_instance`"
  infer_instance
  Hint "目標は `Countable {α}` です。可算無限なら可算です。"
  Hint (hidden := true) "入力例　`exact TextII.countablyInfiniteCountable {α} {hi}`"
  exact TextII.countablyInfiniteCountable α hi

NewTheorem finite_or_infinite TextII.countablyInfiniteCountable

Conclusion "
### 紙の証明
可算な型を有限か無限かで分けます。有限なら左の条件を満たし、無限なら第6問により可算無限です。逆に、有限型には有限個の番号を付けられます。可算無限なら第7問で可算性が従います。ここでは `finite_or_infinite` で有限性について場合分けしました。
"
