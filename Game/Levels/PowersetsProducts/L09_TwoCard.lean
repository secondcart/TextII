import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 9
Title "二つの元から作る部分集合の個数"

Introduction "1 と 2 のそれぞれを入れるか入れないかで四通りになります。"

/-- 二つの元から作る部分集合の個数。表示された命題を証明してください。 -/
Statement : TextII.two.powerset.card = 4 := by
  Hint "冪集合の要素数を具体的に計算できるので  を使います。"
  Hint (hidden := true) "冪集合の要素数を具体的に計算できるので `decide` を使います。"
  decide

Conclusion "2 個の元から得られる部分集合は 2^2 = 4 個です。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 Lean：`decide`"
