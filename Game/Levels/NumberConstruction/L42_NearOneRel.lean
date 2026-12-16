import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 42
Title "定数列1と近似列は同値"

Introduction "
数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

式を整理して `|1 - (1 + TextII.recip n)| < ε` という形で考えてみましょう。
"

/-- 定数列1と近似列は同値。 -/
Statement : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  Hint (strict := true) "任意の正の誤差を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "逆数の評価を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.recipSmall {ε} {hε} with ⟨N, hN⟩`"
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  Hint (strict := true) "同じ添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{N}, ?_⟩`"
  refine ⟨N, ?_⟩
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "差を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change |1 - (1 + TextII.recip {n})| < {ε}`"
  change |1 - (1 + TextII.recip n)| < ε
  Hint (strict := true) "差は逆数の符号反転です。途中で使う `1 - (1 + TextII.recip {n}) = -TextII.recip {n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : 1 - (1 + TextII.recip {n}) = -TextII.recip {n} := by ring`"
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  Hint (strict := true) "絶対値では符号が消えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{he}, abs_neg]`"
  rw [he, abs_neg]
  Hint (strict := true) "目標は `|TextII.recip {n}| < {ε}` です。逆数の評価を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hN} {n} {hn}`"
  exact hN n hn

NewDefinition TextII.constSeq TextII.nearOneSeq
NewTheorem TextII.nearOneCauchy

Conclusion "
### 証明を振り返る
定数列 1 との距離は 1/(n + 1) です。この値はいくらでも小さくなるので、定数列と近似列は同値です。
"
