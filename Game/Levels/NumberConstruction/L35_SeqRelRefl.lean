import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 35
Title "Cauchy 列の関係：反射性"

Introduction "
第34問では一つの列の二つの番号を比べました。二つの列が同じ実数を表すかどうかは、どの項を比べればよいでしょうか。

`TextII.CauchySeq` の元は、数列と Cauchy 条件の証明の組です。例えば `TextII.constSeq a` は第34問を使って `⟨TextII.constRawSeq a, TextII.constCauchy a⟩` と作ります。画面の `↑(TextII.constSeq a)` は、この組から取り出した数列です。

`TextII.seqRel q r` は、同じ番号の項の差の絶対値が 0 に近づくことです。まず左右を同じ列にします。
"

/-- Cauchy 列の関係：反射性。 -/
Statement (q : TextII.CauchySeq) : TextII.seqRel q q := by
  Hint "どれだけ小さい正の誤差を指定されてもよいように、誤差と条件を受け取ります。"
  Hint (hidden := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint "同じ番号の項をそれ自身と比べるなら、どこから条件が成り立ちますか。"
  Hint (hidden := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint "開始番号以降の任意の番号を一つ取ります。"
  Hint (hidden := true) "入力例　`intro n hn`"
  intro n hn
  Hint "同じ項どうしの差と、その絶対値を順に簡約します。"
  Hint (hidden := true) "入力例　`simp only [sub_self, abs_zero]`"
  simp only [sub_self, abs_zero]
  Hint "距離 0 と誤差を比べるには、誤差の正値性を使います。"
  Hint (hidden := true) "入力例　`exact {hε}`"
  exact hε

NewDefinition TextII.CauchySeq TextII.constSeq TextII.seqRel
NewTheorem TextII.constCauchy

Conclusion "
### 紙の証明
任意の正の ε に対し、開始番号を 0 とします。同じ番号の項どうしの距離は常に 0 なので ε 未満です。したがってどの Cauchy 列も自分自身と同値です。
"
