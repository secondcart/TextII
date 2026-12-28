import Game.Topics.Quantifiers
import Mathlib.Tactic.ApplyAt

/-- `cases p` は Bool などの帰納型のコンストラクタに従って場合分けします。 -/
TacticDoc «cases»
/-- `True.intro : True`

`True` の証明を作るコンストラクタです。ゴールが `True` なら `exact True.intro` で閉じられます。 -/
TheoremDoc True.intro as "真の証明（True.intro）"
