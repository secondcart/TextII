import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 9
Title "非可算性は単射の終域に伝わる"

Introduction "非可算性は単射の終域に伝わる。\n\nこの問題の最初の方針：仮定を置くか、任意の対象を固定する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 非可算性は単射の終域に伝わる。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  Hint "終域が可算だと仮定します。"
  Hint (hidden := true) "入力例：`intro hb`。変数名は画面に合わせてください。"
  intro hb
  Hint "仮定を型クラスとして利用できるようにします。"
  Hint (hidden := true) "入力例：`letI : Countable β := hb`。変数名は画面に合わせてください。"
  letI : Countable β := hb
  Hint "命題19.2で定義域も可算になり矛盾します。"
  Hint (hidden := true) "入力例：`exact ha (TextII.countableOfInj f hf)`。変数名は画面に合わせてください。"
  exact ha (TextII.countableOfInj f hf)


Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 終域が可算だと仮定します。 Lean：`intro hb`\n2. 現在のゴールに対応する証明操作を行う。 仮定を型クラスとして利用できるようにします。 Lean：`letI : Countable β := hb`\n3. 得られた証明を現在の結論に適用する。 命題19.2で定義域も可算になり矛盾します。 Lean：`exact ha (TextII.countableOfInj f hf)`"
