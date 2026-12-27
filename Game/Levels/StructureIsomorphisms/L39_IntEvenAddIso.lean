import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 39
Title "整数全体と偶数全体は加法同型"

Introduction "
第30問で乗法については同型にならなかった整数全体と偶数全体です。加法に注目すると、どの写像で同型の存在を示せますか。
"

/-- 整数全体と偶数全体は加法同型。 -/
Statement : TextII.AddIsoExists ℤ TextII.EvenInt := by
  Hint "第25問で使った加法同型を、`Nonempty` の証人として渡しましょう。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.evenAddEquiv⟩`"
  exact ⟨TextII.evenAddEquiv⟩

NewTheorem TextII.addIsoTrans TextII.intEvenAddIso
DisabledTheorem TextII.intEvenAddIso

Conclusion "
### 証明を振り返る
`n ↦ 2n` は整数全体と偶数全体の間の加法同型です。同じ二つの集合でも、加法と乗法では同型の有無が変わります。
"
