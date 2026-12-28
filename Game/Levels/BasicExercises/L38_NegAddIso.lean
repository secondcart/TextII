import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 38
Title "符号反転による加法同型"

Introduction "
第37問の性質を全単射に付け加えたのが `TextII.negAddEquiv : ℤ ≃+ ℤ` です。`≃+` に含まれているどの事実を使えば、毎回計算し直さずに済むでしょうか。
"

/-- 符号反転による加法同型。 -/
Statement (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  Hint "加法同型の `.map_add` に二つの整数を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.negAddEquiv.map_add {m} {n}`"
  exact TextII.negAddEquiv.map_add m n

NewDefinition TextII.negAddEquiv
NewTheorem TextII.negPreservesAdd

Conclusion "
### 紙の証明
符号反転は全単射で、和を和に移します。この二つを備えた加法同型には、和の像が像の和に等しいという性質が含まれます。`map_add` はその性質を指定した二元に適用します。
"
