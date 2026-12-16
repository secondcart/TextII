import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 30
Title "自然数の組は可算無限"

Introduction "
組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

ここで示すのは `TextII.CountablyInfinite (ℕ × ℕ)` です。
"

/-- 自然数の組は可算無限。 -/
Statement : TextII.CountablyInfinite (ℕ × ℕ) := by
  Hint (strict := true) "対角線の全単射を逆向きに利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.diagEquiv.symm⟩`"
  exact ⟨TextII.diagEquiv.symm⟩

NewDefinition TextII.diagEquiv
NewTheorem TextII.diagSurj

Conclusion "
### 紙の証明
二つの座標の和が等しい組を一列に並べ、和の小さい列から順に番号を付ける。列内でも列をまたいでも重複がなく、次の番号に必ず進める。よって番号付けは全単射で、逆にたどれば全ての組を列挙できる。
"
