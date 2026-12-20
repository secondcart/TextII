import Game.Doc.CoreObjects
import Game.Topics.Maps

World "Maps"
Level 11
Title "空の定義域からの写像は一つ"

Introduction "
`Fin 0` には入力が一つもありません。終域が空でも、そこへの写像は作れるでしょうか。`Fin.elim0` は、存在し得ない `Fin 0` の元を引数に取って任意の型の値を返せる関数です。一意性には第10問の外延性が使えます。
"

/-- 空の定義域からの写像は一つ。 -/
Statement {β : Type*} : ∃! f : Fin 0 → β, True := by
  Hint "空の型を定義域とする関数には何が使えますか。その関数と `True` の証明を与え、一意性を残します。"
  Hint (hidden := true) "入力例　`refine ⟨Fin.elim0, True.intro, ?_⟩`"
  refine ⟨Fin.elim0, True.intro, ?_⟩
  Hint "別の写像 g を取ります。"
  Hint (hidden := true) "入力例　`intro g hg`"
  intro g hg
  Hint "写像の等号を入力ごとの等号に変えます。"
  Hint (hidden := true) "入力例　`funext i`"
  funext i
  Hint "`Fin 0` の元は存在しないため、この仮定から任意の目標が従います。"
  Hint (hidden := true) "入力例　`exact Fin.elim0 {i}`"
  exact Fin.elim0 i

NewDefinition Fin.elim0

Conclusion "
### 証明を振り返る
空の定義域には二つの写像の値が食い違う入力がありません。したがってどの二写像も各点で一致し、写像として等しくなります。
"
