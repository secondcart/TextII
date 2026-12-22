import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 27
Title "全射性：同じ対角線を進む"

Introduction "
第26問と違って、まだ同じ対角線を進めます。組 (a, b + 1) から (a + 1, b) へ移るとき、番号の式のうち変わらない部分はどこでしょうか。
"

/-- 全射性：同じ対角線を進む。 -/
Statement (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  Hint "二つの番号を、対角線の開始番号とその中での位置に分けて書きましょう。"
  Hint (hidden := true) "入力例　`simp only [TextII.diagCode] at {h} ⊢`"
  simp only [TextII.diagCode] at h ⊢
  Hint (strict := true) "第一成分を増やして第二成分を減らしたとき、二成分の和はどうなりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : {a} + 1 + {b} = {a} + ({b} + 1) := by omega`"
  have hs : a + 1 + b = a + (b + 1) := by omega
  Hint "二つの三角数の引数を同じ順にそろえます。"
  Hint (hidden := true) "入力例　`rw [{hs}]`"
  rw [hs]
  Hint "共通の開始番号を固定すると、第一成分だけが 1 増えています。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.diagNextRow

Conclusion "
### 証明を振り返る
成分の和が等しいため三角数の項は共通です。先頭からの位置を表す第一成分だけが 1 増えるので、番号も 1 増えます。
"
