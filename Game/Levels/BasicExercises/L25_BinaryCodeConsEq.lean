import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 25
Title "同じ符号なら先頭と残りの符号が一致"

Introduction "
第15問では番号の偶奇からビットが決まりました。二つの空でない列の符号が等しいとき、先頭に加えて、残りの列についてどこまで言えるでしょうか。
"

/-- 同じ符号なら先頭と残りの符号が一致。 -/
Statement (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  Hint "二つの先頭のビットをそれぞれ場合分けします。"
  Hint (hidden := true) "入力例　`cases {b} <;> cases {c}`"
  cases b <;> cases c
  Hint "`false` どうしなので、仮定の符号を二倍に 1 を加えた式にします。"
  Hint (hidden := true) "入力例　`simp [TextII.binaryCode] at {h}`"
  simp [TextII.binaryCode] at h
  Hint "先頭はすでに一致しています。残りの符号の等号を取り出します。"
  Hint (hidden := true) "入力例　`exact ⟨rfl, by omega⟩`"
  exact ⟨rfl, by omega⟩
  Hint "先頭が異なる枝で、仮定の両辺をそれぞれの規則で計算します。"
  Hint (hidden := true) "入力例　`simp [TextII.binaryCode] at {h}`"
  simp [TextII.binaryCode] at h
  Hint "奇数と偶数の一致は不可能です。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "左右を入れ替えた枝でも先頭に対応する規則を使います。"
  Hint (hidden := true) "入力例　`simp [TextII.binaryCode] at {h}`"
  simp [TextII.binaryCode] at h
  Hint "今度は偶数と奇数の一致が矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "`true` どうしでは、どちらにも 2 を足す規則になります。"
  Hint (hidden := true) "入力例　`simp [TextII.binaryCode] at {h}`"
  simp [TextII.binaryCode] at h
  Hint "先頭の一致に、残りの符号の等号を添えます。"
  Hint (hidden := true) "入力例　`exact ⟨rfl, by omega⟩`"
  exact ⟨rfl, by omega⟩

NewTheorem TextII.binaryCodeConsPos

Conclusion "
### 証明を振り返る
符号の偶奇が同じなら先頭は一致します。両辺から同じ加数を除いて二倍を消すと、残りの符号も一致します。ここで得たのは残りの**符号**の等号です。残りの**列**の等号へ進むところが帰納法の出番です。
"
