import Game.Levels.CantorTheorem.L01_PowersetMem
import Game.Levels.CantorTheorem.L02_SelfInPowerset
import Game.Levels.CantorTheorem.L03_MemDiagonal
import Game.Levels.CantorTheorem.L04_NegOfIff
import Game.Levels.CantorTheorem.L05_NotIffNot
import Game.Levels.CantorTheorem.L06_DiagonalNe
import Game.Levels.CantorTheorem.L07_MissingRange
import Game.Levels.CantorTheorem.L08_NoSurj
import Game.Levels.CantorTheorem.L09_SingletonMem
import Game.Levels.CantorTheorem.L10_SingletonInj
import Game.Levels.CantorTheorem.L11_SizeLE
import Game.Levels.CantorTheorem.L12_NoEquiv
import Game.Levels.CantorTheorem.L13_Strict
import Game.Levels.CantorTheorem.L14_EmptyPowerNonempty
import Game.Levels.CantorTheorem.L15_EmptyPowerUnique
import Game.Levels.CantorTheorem.L16_EmptyStrict
import Game.Levels.CantorTheorem.L17_ThreeDiagonal
import Game.Levels.CantorTheorem.L18_ThreeNoHit
import Game.Levels.CantorTheorem.L19_PowerAgain
import Game.Levels.CantorTheorem.L20_PowerHierarchy
import Game.Levels.CantorTheorem.L21_NoGreatestSize
import Game.Levels.CantorTheorem.L22_ExerciseInj
import Game.Levels.CantorTheorem.L23_ExerciseCantor
import Game.Levels.CantorTheorem.L24_TwoCard
import Game.Levels.CantorTheorem.L25_TwoPowerCard
import Game.Levels.CantorTheorem.L26_ExerciseCard
import Game.Levels.CantorTheorem.L27_ExerciseDiagonal
import Game.Levels.CantorTheorem.L28_ExerciseNe
import Game.Levels.CantorTheorem.L29_DecodeOutside
import Game.Levels.CantorTheorem.L30_DecodeEncode
import Game.Levels.CantorTheorem.L31_DecodeSurj
import Game.Levels.CantorTheorem.L32_NoReverseInj
import Game.Levels.CantorTheorem.L33_NoReverseEmbedding

World "CantorTheorem"
Title "第21回　Cantorの定理"
Introduction "
対角集合を構成し、冪集合の濃度が元の集合より真に大きいことを証明します。
"
Conclusion "
対角集合は、候補のどの像とも少なくとも一か所で異なります。この仕組みは元の集合が空でも働きます。

次に学べるのは第22回「素朴な集合論の限界」です。
"
