import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 27
Title "全射性の準備：同じ対角線を進む"

Introduction "
組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

式を整理して `TextII.tri (a + 1 + b) + (a + 1) = k + 1` という形で考えてみましょう。
"

/-- 全射性の準備：同じ対角線を進む。 -/
Statement (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  Hint (strict := true) "現在の番号の式を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.tri ({a} + ({b} + 1)) + {a} = {k} at {h}`"
  change TextII.tri (a + (b + 1)) + a = k at h
  Hint (strict := true) "次の組の番号の式を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.tri ({a} + 1 + {b}) + ({a} + 1) = {k} + 1`"
  change TextII.tri (a + 1 + b) + (a + 1) = k + 1
  Hint (strict := true) "対角線の和は変わりません。途中で使う `{a} + 1 + {b} = {a} + ({b} + 1)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : {a} + 1 + {b} = {a} + ({b} + 1) := by omega`"
  have hs : a + 1 + b = a + (b + 1) := by omega
  Hint (strict := true) "三角数の引数を共通にします。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hs}]`"
  rw [hs]
  Hint (strict := true) "第一成分が1増えたので番号も1増えます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.diagNextRow

Conclusion "
### 証明を振り返る
(a, b + 1) から (a + 1, b) に移っても成分の和は変わりません。同じ対角線上で第一成分が 1 増える分だけ番号も増えます。
"
