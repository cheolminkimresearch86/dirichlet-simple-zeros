module

public import W10CGLSignQUCells00
public import W10CGLSignQUCells01
public import W10CGLSignQUCells02
public import W10CGLSignQUCells03
public import W10CGLSignQUCells04
public import W10CGLSignQUCells05
public import W10CGLSignQUCells06
public import W10CGLSignQUCells07
public import W10CGLSignQUCells08
public import W10CGLSignQUCells09
public import W10CGLSignQUCells10
public import W10CGLSignQUCells11
public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open W8Bernstein W10CGL.CellsQU
theorem QU_positive (x : ℝ) (hx : 0 ≤ x) : 0 < eval QUCoeffs x := by
  by_cases h28 : x * 1 < 36
  · by_cases h14 : x * 1 < 13
    · by_cases h7 : x * 16 < 56
      · by_cases h3 : x * 8 < 27
        · by_cases h1 : x * 1 < 3
          · by_cases h0 : x * 1 < 2
            · exact positive_interval 0 2 1 (by decide) leaf0 (by push_cast; linarith only [hx]) (by push_cast; linarith only [h0])
            · exact positive_interval 2 3 1 (by decide) leaf1 (by push_cast; linarith only [h0]) (by push_cast; linarith only [h1])
          · by_cases h2 : x * 4 < 13
            · exact positive_interval 12 13 4 (by decide) leaf2 (by push_cast; linarith only [h1]) (by push_cast; linarith only [h2])
            · exact positive_interval 26 27 8 (by decide) leaf3 (by push_cast; linarith only [h2]) (by push_cast; linarith only [h3])
        · by_cases h5 : x * 64 < 219
          · by_cases h4 : x * 32 < 109
            · exact positive_interval 108 109 32 (by decide) leaf4 (by push_cast; linarith only [h3]) (by push_cast; linarith only [h4])
            · exact positive_interval 218 219 64 (by decide) leaf5 (by push_cast; linarith only [h4]) (by push_cast; linarith only [h5])
          · by_cases h6 : x * 64 < 220
            · exact positive_interval 219 220 64 (by decide) leaf6 (by push_cast; linarith only [h5]) (by push_cast; linarith only [h6])
            · exact positive_interval 55 56 16 (by decide) leaf7 (by push_cast; linarith only [h6]) (by push_cast; linarith only [h7])
      · by_cases h11 : x * 1 < 11
        · by_cases h9 : x * 1 < 8
          · by_cases h8 : x * 2 < 8
            · exact positive_interval 7 8 2 (by decide) leaf8 (by push_cast; linarith only [h7]) (by push_cast; linarith only [h8])
            · exact positive_interval 4 8 1 (by decide) leaf9 (by push_cast; linarith only [h8]) (by push_cast; linarith only [h9])
          · by_cases h10 : x * 1 < 10
            · exact positive_interval 8 10 1 (by decide) leaf10 (by push_cast; linarith only [h9]) (by push_cast; linarith only [h10])
            · exact positive_interval 10 11 1 (by decide) leaf11 (by push_cast; linarith only [h10]) (by push_cast; linarith only [h11])
        · by_cases h13 : x * 2 < 24
          · by_cases h12 : x * 2 < 23
            · exact positive_interval 22 23 2 (by decide) leaf12 (by push_cast; linarith only [h11]) (by push_cast; linarith only [h12])
            · exact positive_interval 23 24 2 (by decide) leaf13 (by push_cast; linarith only [h12]) (by push_cast; linarith only [h13])
          · exact positive_interval 12 13 1 (by decide) leaf14 (by push_cast; linarith only [h13]) (by push_cast; linarith only [h14])
    · by_cases h21 : x * 1 < 24
      · by_cases h18 : x * 1 < 16
        · by_cases h16 : x * 4 < 54
          · by_cases h15 : x * 4 < 53
            · exact positive_interval 52 53 4 (by decide) leaf15 (by push_cast; linarith only [h14]) (by push_cast; linarith only [h15])
            · exact positive_interval 53 54 4 (by decide) leaf16 (by push_cast; linarith only [h15]) (by push_cast; linarith only [h16])
          · by_cases h17 : x * 2 < 28
            · exact positive_interval 27 28 2 (by decide) leaf17 (by push_cast; linarith only [h16]) (by push_cast; linarith only [h17])
            · exact positive_interval 14 16 1 (by decide) leaf18 (by push_cast; linarith only [h17]) (by push_cast; linarith only [h18])
        · by_cases h20 : x * 1 < 22
          · by_cases h19 : x * 1 < 20
            · exact positive_interval 16 20 1 (by decide) leaf19 (by push_cast; linarith only [h18]) (by push_cast; linarith only [h19])
            · exact positive_interval 20 22 1 (by decide) leaf20 (by push_cast; linarith only [h19]) (by push_cast; linarith only [h20])
          · exact positive_interval 22 24 1 (by decide) leaf21 (by push_cast; linarith only [h20]) (by push_cast; linarith only [h21])
      · by_cases h25 : x * 1 < 30
        · by_cases h23 : x * 1 < 27
          · by_cases h22 : x * 1 < 26
            · exact positive_interval 24 26 1 (by decide) leaf22 (by push_cast; linarith only [h21]) (by push_cast; linarith only [h22])
            · exact positive_interval 26 27 1 (by decide) leaf23 (by push_cast; linarith only [h22]) (by push_cast; linarith only [h23])
          · by_cases h24 : x * 1 < 28
            · exact positive_interval 27 28 1 (by decide) leaf24 (by push_cast; linarith only [h23]) (by push_cast; linarith only [h24])
            · exact positive_interval 28 30 1 (by decide) leaf25 (by push_cast; linarith only [h24]) (by push_cast; linarith only [h25])
        · by_cases h27 : x * 1 < 34
          · by_cases h26 : x * 1 < 32
            · exact positive_interval 30 32 1 (by decide) leaf26 (by push_cast; linarith only [h25]) (by push_cast; linarith only [h26])
            · exact positive_interval 32 34 1 (by decide) leaf27 (by push_cast; linarith only [h26]) (by push_cast; linarith only [h27])
          · exact positive_interval 34 36 1 (by decide) leaf28 (by push_cast; linarith only [h27]) (by push_cast; linarith only [h28])
  · by_cases h42 : x * 1 < 80
    · by_cases h35 : x * 1 < 56
      · by_cases h32 : x * 1 < 48
        · by_cases h30 : x * 1 < 44
          · by_cases h29 : x * 1 < 40
            · exact positive_interval 36 40 1 (by decide) leaf29 (by push_cast; linarith only [h28]) (by push_cast; linarith only [h29])
            · exact positive_interval 40 44 1 (by decide) leaf30 (by push_cast; linarith only [h29]) (by push_cast; linarith only [h30])
          · by_cases h31 : x * 1 < 46
            · exact positive_interval 44 46 1 (by decide) leaf31 (by push_cast; linarith only [h30]) (by push_cast; linarith only [h31])
            · exact positive_interval 46 48 1 (by decide) leaf32 (by push_cast; linarith only [h31]) (by push_cast; linarith only [h32])
        · by_cases h34 : x * 1 < 52
          · by_cases h33 : x * 1 < 50
            · exact positive_interval 48 50 1 (by decide) leaf33 (by push_cast; linarith only [h32]) (by push_cast; linarith only [h33])
            · exact positive_interval 50 52 1 (by decide) leaf34 (by push_cast; linarith only [h33]) (by push_cast; linarith only [h34])
          · exact positive_interval 52 56 1 (by decide) leaf35 (by push_cast; linarith only [h34]) (by push_cast; linarith only [h35])
      · by_cases h39 : x * 1 < 72
        · by_cases h37 : x * 1 < 66
          · by_cases h36 : x * 1 < 64
            · exact positive_interval 56 64 1 (by decide) leaf36 (by push_cast; linarith only [h35]) (by push_cast; linarith only [h36])
            · exact positive_interval 64 66 1 (by decide) leaf37 (by push_cast; linarith only [h36]) (by push_cast; linarith only [h37])
          · by_cases h38 : x * 1 < 68
            · exact positive_interval 66 68 1 (by decide) leaf38 (by push_cast; linarith only [h37]) (by push_cast; linarith only [h38])
            · exact positive_interval 68 72 1 (by decide) leaf39 (by push_cast; linarith only [h38]) (by push_cast; linarith only [h39])
        · by_cases h41 : x * 1 < 78
          · by_cases h40 : x * 1 < 76
            · exact positive_interval 72 76 1 (by decide) leaf40 (by push_cast; linarith only [h39]) (by push_cast; linarith only [h40])
            · exact positive_interval 76 78 1 (by decide) leaf41 (by push_cast; linarith only [h40]) (by push_cast; linarith only [h41])
          · exact positive_interval 78 80 1 (by decide) leaf42 (by push_cast; linarith only [h41]) (by push_cast; linarith only [h42])
    · by_cases h49 : x * 1 < 144
      · by_cases h46 : x * 1 < 116
        · by_cases h44 : x * 1 < 112
          · by_cases h43 : x * 1 < 96
            · exact positive_interval 80 96 1 (by decide) leaf43 (by push_cast; linarith only [h42]) (by push_cast; linarith only [h43])
            · exact positive_interval 96 112 1 (by decide) leaf44 (by push_cast; linarith only [h43]) (by push_cast; linarith only [h44])
          · by_cases h45 : x * 1 < 114
            · exact positive_interval 112 114 1 (by decide) leaf45 (by push_cast; linarith only [h44]) (by push_cast; linarith only [h45])
            · exact positive_interval 114 116 1 (by decide) leaf46 (by push_cast; linarith only [h45]) (by push_cast; linarith only [h46])
        · by_cases h48 : x * 1 < 128
          · by_cases h47 : x * 1 < 120
            · exact positive_interval 116 120 1 (by decide) leaf47 (by push_cast; linarith only [h46]) (by push_cast; linarith only [h47])
            · exact positive_interval 120 128 1 (by decide) leaf48 (by push_cast; linarith only [h47]) (by push_cast; linarith only [h48])
          · exact positive_interval 128 144 1 (by decide) leaf49 (by push_cast; linarith only [h48]) (by push_cast; linarith only [h49])
      · by_cases h53 : x * 1 < 256
        · by_cases h51 : x * 1 < 160
          · by_cases h50 : x * 1 < 152
            · exact positive_interval 144 152 1 (by decide) leaf50 (by push_cast; linarith only [h49]) (by push_cast; linarith only [h50])
            · exact positive_interval 152 160 1 (by decide) leaf51 (by push_cast; linarith only [h50]) (by push_cast; linarith only [h51])
          · by_cases h52 : x * 1 < 192
            · exact positive_interval 160 192 1 (by decide) leaf52 (by push_cast; linarith only [h51]) (by push_cast; linarith only [h52])
            · exact positive_interval 192 256 1 (by decide) leaf53 (by push_cast; linarith only [h52]) (by push_cast; linarith only [h53])
        · by_cases h55 : x * 1 < 1024
          · by_cases h54 : x * 1 < 512
            · exact positive_interval 256 512 1 (by decide) leaf54 (by push_cast; linarith only [h53]) (by push_cast; linarith only [h54])
            · exact positive_interval 512 1024 1 (by decide) leaf55 (by push_cast; linarith only [h54]) (by push_cast; linarith only [h55])
          · exact positive_tail 1024 tailCert (by push_cast; linarith only [h55])

end W10CGL
