import Game.Doc.Support
import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 26
Title "全射性の準備：次の対角線へ"

Introduction "
組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

式を整理して `TextII.tri (0 + (a + 1)) + 0 = k + 1` という形で考えてみましょう。
"

/-- 全射性の準備：次の対角線へ。 -/
Statement (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  Hint (strict := true) "現在の番号の式を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.tri ({a} + 0) + {a} = {k} at {h}`"
  change TextII.tri (a + 0) + a = k at h
  Hint (strict := true) "次の対角線の最初の組を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.tri (0 + ({a} + 1)) + 0 = {k} + 1`"
  change TextII.tri (0 + (a + 1)) + 0 = k + 1
  Hint (strict := true) "0との加法だけを簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Nat.add_zero, Nat.zero_add] at {h} ⊢`"
  simp only [Nat.add_zero, Nat.zero_add] at h ⊢
  Hint (strict := true) "三角数の再帰定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.tri {a} + ({a} + 1) = {k} + 1`"
  change TextII.tri a + (a + 1) = k + 1
  Hint (strict := true) "現在の番号より1大きいことを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.diagInj Nat.zero_add

Conclusion "
### 証明を振り返る
(a, 0) はその対角線の最後の点です。次の対角線の最初の点 (0, a + 1) に移ると、番号はちょうど一つ増えます。
"
